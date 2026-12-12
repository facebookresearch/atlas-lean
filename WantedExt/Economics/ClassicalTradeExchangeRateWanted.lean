/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical trade and exchange-rate theorems

This module fixes the Heckscher–Ohlin model, the two-good trade model with border taxes and the
sticky-price monetary model of a small open economy, and states the Heckscher–Ohlin trade
theorem, Samuelson's factor-price equalization theorem, Lerner's symmetry theorem and Dornbusch's
exchange-rate overshooting theorem.
-/

@[expose] public section

namespace WantedExt.Economics.ClassicalTradeExchangeRateWanted

/-! ### The Heckscher–Ohlin model -/

/-- **Unit cost function.** For a production function $f(K, L)$ and factor prices $(w, r)$, the
unit cost is $c(w, r) = \inf \{ w L + r K : K, L \ge 0,\ f(K, L) \ge 1 \}$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
noncomputable def unitCost (f : ℝ → ℝ → ℝ) (w r : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ 1 ≤ f K L ∧ z = w * L + r * K}

/-- **Cost-minimizing unit input requirements.** The functions $a_K(w, r)$ and $a_L(w, r)$ are
cost-minimizing unit input requirements for $f$ when, at all factor prices $w, r > 0$, they are
nonnegative in capital and positive in labor,
produce at least one unit, $f(a_K, a_L) \ge 1$, and cost exactly the unit cost,
$w a_L + r a_K = c(w, r)$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
def IsUnitInputRequirement (f : ℝ → ℝ → ℝ) (aK aL : ℝ → ℝ → ℝ) : Prop :=
  ∀ w r : ℝ, 0 < w → 0 < r →
    0 ≤ aK w r ∧ 0 < aL w r ∧ 1 ≤ f (aK w r) (aL w r) ∧
      w * aL w r + r * aK w r = unitCost f w r

/-- **Heckscher–Ohlin technology.** Two goods $i \in \{1, 2\}$ (indexed $0$ and $1$) are produced
from capital $K$ and labor $L$ by production functions $f_i(K, L)$, shared by both countries, that
are nondecreasing, homogeneous of degree one and strictly quasi-concave on the positive quadrant,
with cost-minimizing unit input requirements $a_{Ki}(w, r)$, $a_{Li}(w, r)$. Good 1 is capital
intensive with no factor-intensity reversals:
$a_{K1}/a_{L1} > a_{K2}/a_{L2}$ at all factor prices $w, r > 0$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
structure HOTechnology where
  /-- The production function $f_i(K, L)$ of good $i$; index $0$ is good 1, index $1$ good 2. -/
  f : Fin 2 → ℝ → ℝ → ℝ
  /-- The cost-minimizing capital input per unit of good $i$ at factor prices $(w, r)$. -/
  aK : Fin 2 → ℝ → ℝ → ℝ
  /-- The cost-minimizing labor input per unit of good $i$ at factor prices $(w, r)$. -/
  aL : Fin 2 → ℝ → ℝ → ℝ
  /-- Production functions are nondecreasing in both inputs. -/
  mono : ∀ (i : Fin 2) (K K' L L' : ℝ), 0 ≤ K → 0 ≤ L → K ≤ K' → L ≤ L' →
    f i K L ≤ f i K' L'
  /-- Production functions are homogeneous of degree one. -/
  homog : ∀ (i : Fin 2) (t K L : ℝ), 0 < t → 0 ≤ K → 0 ≤ L →
    f i (t * K) (t * L) = t * f i K L
  /-- Production functions are strictly quasi-concave on the positive quadrant. -/
  strictQuasiconcave : ∀ (i : Fin 2) (K L K' L' s : ℝ), 0 < K → 0 < L → 0 < K' → 0 < L' →
    (K, L) ≠ (K', L') → 0 < s → s < 1 →
      min (f i K L) (f i K' L') < f i (s * K + (1 - s) * K') (s * L + (1 - s) * L')
  /-- The input functions are cost-minimizing unit input requirements. -/
  unitInput : ∀ i : Fin 2, IsUnitInputRequirement (f i) (aK i) (aL i)
  /-- Good 1 is capital intensive at all factor prices, with no factor-intensity reversals. -/
  capitalIntensive : ∀ w r : ℝ, 0 < w → 0 < r →
    aK 1 w r * aL 0 w r < aK 0 w r * aL 1 w r

/-- **Utility maximization on a budget set.** At goods prices $(p_1, p_2)$ and income $I$, the
bundle $D \ge 0$ maximizes the utility $V$ over the budget set
$\{x \ge 0 : p_1 x_1 + p_2 x_2 \le I\}$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
def IsUtilityMaximizer (V : ℝ × ℝ → ℝ) (p₁ p₂ I : ℝ) (D : ℝ × ℝ) : Prop :=
  0 ≤ D.1 ∧ 0 ≤ D.2 ∧ p₁ * D.1 + p₂ * D.2 ≤ I ∧
    ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → p₁ * x.1 + p₂ * x.2 ≤ I → V x ≤ V D

/-- **Homothetic preferences.** The utility $V$ is homothetic when $V(x) \le V(x')$ implies
$V(t x) \le V(t x')$ for all bundles $x, x' \ge 0$ and every $t > 0$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
def IsHomothetic (V : ℝ × ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (x x' : ℝ × ℝ), 0 < t → 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ x'.1 → 0 ≤ x'.2 → V x ≤ V x' →
    V (t * x.1, t * x.2) ≤ V (t * x'.1, t * x'.2)

/-- **Competitive equilibrium of one country.** At goods prices $(p_1, p_2)$, a country with
endowment $(K, L)$ has factor prices $w, r > 0$, outputs $y \ge 0$ and demand $D$ such that
$p_i \le c_i(w, r)$ with equality for each good produced in positive quantity, factor markets
clear, $a_{L1} y_1 + a_{L2} y_2 = L$ and $a_{K1} y_1 + a_{K2} y_2 = K$, and $D$ maximizes the
common utility $V$ subject to $p_1 D_1 + p_2 D_2 \le w L + r K$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
def IsCountryEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ) (K L p₁ p₂ w r : ℝ)
    (y D : ℝ × ℝ) : Prop :=
  0 < w ∧ 0 < r ∧ 0 ≤ y.1 ∧ 0 ≤ y.2 ∧
    p₁ ≤ unitCost (T.f 0) w r ∧ p₂ ≤ unitCost (T.f 1) w r ∧
    (0 < y.1 → p₁ = unitCost (T.f 0) w r) ∧ (0 < y.2 → p₂ = unitCost (T.f 1) w r) ∧
    T.aL 0 w r * y.1 + T.aL 1 w r * y.2 = L ∧ T.aK 0 w r * y.1 + T.aK 1 w r * y.2 = K ∧
    IsUtilityMaximizer V p₁ p₂ (w * L + r * K) D

/-- **Autarky equilibrium.** A competitive equilibrium of one country in which its own goods
markets clear, $D = y$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
def IsAutarkyEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ) (K L p₁ p₂ w r : ℝ)
    (y : ℝ × ℝ) : Prop :=
  IsCountryEquilibrium T V K L p₁ p₂ w r y y

/-- **Free-trade equilibrium.** Countries $H$ and $F$ face the same goods prices $(p_1, p_2)$,
each is in a competitive equilibrium with its own factor prices, and world markets for both goods
clear, $D^H + D^F = y^H + y^F$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
def IsFreeTradeEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ)
    (KH LH KF LF p₁ p₂ wH rH wF rF : ℝ) (yH yF DH DF : ℝ × ℝ) : Prop :=
  IsCountryEquilibrium T V KH LH p₁ p₂ wH rH yH DH ∧
    IsCountryEquilibrium T V KF LF p₁ p₂ wF rF yF DF ∧
    DH.1 + DF.1 = yH.1 + yF.1 ∧ DH.2 + DF.2 = yH.2 + yF.2

/-- **Heckscher–Ohlin trade theorem.** In the Heckscher–Ohlin model with good 1 capital intensive
and no factor-intensity reversals, identical homothetic preferences whose relative demand
$D_1 / D_2 = \rho(p_1 / p_2)$ is strictly decreasing (every utility maximizer at positive prices
and income spends its whole income and buys a positive amount of good 2), suppose country $H$ is
capital abundant in the physical sense, $K^H / L^H > K^F / L^F$, and both countries are
incompletely specialized in autarky. Then:

1. autarky relative prices satisfy $p^H_{\mathrm{aut}} < p^F_{\mathrm{aut}}$, where
   $p = p_1 / p_2$, and $H$ is capital abundant in the price sense,
   $(r/w)^H_{\mathrm{aut}} < (r/w)^F_{\mathrm{aut}}$;
2. in every free-trade equilibrium at positive prices in which both countries are incompletely
   specialized, $H$ exports the capital-intensive good and imports the labor-intensive good:
   $y^H_1 - D^H_1 > 0$ and $y^H_2 - D^H_2 < 0$.

Source: Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of
Economic Studies 24(1):1–10, 1956, https://doi.org/10.2307/2296232. -/
public theorem_wanted heckscherOhlin_tradePattern (T : HOTechnology) (V : ℝ × ℝ → ℝ)
    (ρ : ℝ → ℝ) (hV : IsHomothetic V) (hρ : StrictAntiOn ρ (Set.Ioi 0))
    (hdemand : ∀ (p₁ p₂ I : ℝ) (D : ℝ × ℝ), 0 < p₁ → 0 < p₂ → 0 < I →
      IsUtilityMaximizer V p₁ p₂ I D →
        p₁ * D.1 + p₂ * D.2 = I ∧ 0 < D.2 ∧ D.1 = ρ (p₁ / p₂) * D.2)
    (KH LH KF LF : ℝ) (hKH : 0 < KH) (hLH : 0 < LH) (hKF : 0 < KF) (hLF : 0 < LF)
    (habund : KF * LH < KH * LF)
    (pH₁ pH₂ wH rH pF₁ pF₂ wF rF : ℝ) (yH yF : ℝ × ℝ)
    (hautH : IsAutarkyEquilibrium T V KH LH pH₁ pH₂ wH rH yH)
    (hautF : IsAutarkyEquilibrium T V KF LF pF₁ pF₂ wF rF yF)
    (hincH : 0 < yH.1 ∧ 0 < yH.2) (hincF : 0 < yF.1 ∧ 0 < yF.2) :
    pH₁ / pH₂ < pF₁ / pF₂ ∧ rH / wH < rF / wF ∧
      ∀ (q₁ q₂ wH' rH' wF' rF' : ℝ) (zH zF DH DF : ℝ × ℝ), 0 < q₁ → 0 < q₂ →
        IsFreeTradeEquilibrium T V KH LH KF LF q₁ q₂ wH' rH' wF' rF' zH zF DH DF →
        0 < zH.1 → 0 < zH.2 → 0 < zF.1 → 0 < zF.2 →
          0 < zH.1 - DH.1 ∧ zH.2 - DH.2 < 0

/-- **Samuelson's factor-price equalization theorem.** In the Heckscher–Ohlin model with
identical constant-returns technologies and good 1 capital intensive with no factor-intensity
reversals, the unit-cost map $(w, r) \mapsto (c_1(w, r), c_2(w, r))$ is injective on
$w, r > 0$. Consequently, if both countries face the same goods prices $(p_1, p_2)$ and both are
incompletely specialized competitive equilibria, then $w^H = w^F$ and $r^H = r^F$.

Source: Paul A. Samuelson, "International Trade and the Equalisation of Factor Prices",
The Economic Journal 58(230):163–184, 1948, https://doi.org/10.2307/2225933; Paul A. Samuelson,
"International Factor-Price Equalisation Once Again", The Economic Journal 59(234):181–197, 1949,
https://doi.org/10.2307/2226683. -/
public theorem_wanted samuelson_factorPriceEqualization (T : HOTechnology) :
    Set.InjOn (fun x : ℝ × ℝ => (unitCost (T.f 0) x.1 x.2, unitCost (T.f 1) x.1 x.2))
        {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2} ∧
      ∀ (V : ℝ × ℝ → ℝ) (KH LH KF LF p₁ p₂ wH rH wF rF : ℝ) (yH yF DH DF : ℝ × ℝ),
        IsCountryEquilibrium T V KH LH p₁ p₂ wH rH yH DH →
        IsCountryEquilibrium T V KF LF p₁ p₂ wF rF yF DF →
        0 < yH.1 → 0 < yH.2 → 0 < yF.1 → 0 < yF.2 → wH = wF ∧ rH = rF

/-! ### The two-good trade model with border taxes -/

/-- **Competitive equilibrium with border taxes.** At world prices $(p^*_x, p^*_m)$, domestic
prices $(q_x, q_m)$ and lump-sum revenue $T$, the production plan $y \in Y$ maximizes
$q_x y_x + q_m y_m$ over $Y$, the bundle $c \ge 0$ maximizes $U$ over bundles $c' \ge 0$ with
$q_x c'_x + q_m c'_m \le q_x y_x + q_m y_m + T$, and trade is balanced at world prices,
$p^*_x (y_x - c_x) = p^*_m (c_m - y_m)$.

Source: A. P. Lerner, "The Symmetry between Import and Export Taxes", Economica
3(11):306–313, 1936, https://doi.org/10.2307/2549223. -/
def IsBorderTaxEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm qx qm T : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  y ∈ Y ∧ (∀ y' ∈ Y, qx * y'.1 + qm * y'.2 ≤ qx * y.1 + qm * y.2) ∧
    0 ≤ c.1 ∧ 0 ≤ c.2 ∧ qx * c.1 + qm * c.2 ≤ qx * y.1 + qm * y.2 + T ∧
    (∀ c' : ℝ × ℝ, 0 ≤ c'.1 → 0 ≤ c'.2 → qx * c'.1 + qm * c'.2 ≤ qx * y.1 + qm * y.2 + T →
      U c' ≤ U c) ∧
    px * (y.1 - c.1) = pm * (c.2 - y.2)

/-- **Equilibrium under an ad valorem import tariff.** Domestic prices are
$(p^*_x, (1 + t) p^*_m)$ and the revenue $T = t p^*_m (c_m - y_m)$ is returned lump sum.

Source: A. P. Lerner, "The Symmetry between Import and Export Taxes", Economica
3(11):306–313, 1936, https://doi.org/10.2307/2549223. -/
def IsTariffEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm t : ℝ) (y c : ℝ × ℝ) :
    Prop :=
  IsBorderTaxEquilibrium Y U px pm px ((1 + t) * pm) (t * pm * (c.2 - y.2)) y c

/-- **Equilibrium under an ad valorem export tax.** Domestic prices are
$(p^*_x / (1 + t), p^*_m)$ and the revenue $T = \frac{t}{1+t} p^*_x (y_x - c_x)$ is returned
lump sum.

Source: A. P. Lerner, "The Symmetry between Import and Export Taxes", Economica
3(11):306–313, 1936, https://doi.org/10.2307/2549223. -/
def IsExportTaxEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm t : ℝ) (y c : ℝ × ℝ) :
    Prop :=
  IsBorderTaxEquilibrium Y U px pm (px / (1 + t)) pm (t / (1 + t) * px * (y.1 - c.1)) y c

/-- **Lerner's symmetry theorem.** In the two-good trade model with a convex production set and
revenue returned lump sum, fix world prices $p^*_x, p^*_m > 0$ and a rate $t > 0$. A production
plan $y$ and consumption bundle $c$ form an equilibrium under the import tariff at rate $t$ if and
only if they form an equilibrium under the export tax at rate $t$; the export-tax domestic prices
are the tariff domestic prices scaled by $1 / (1 + t)$,
$(p^*_x / (1 + t), p^*_m) = \frac{1}{1 + t} (p^*_x, (1 + t) p^*_m)$, so domestic relative prices,
production, consumption and trade flows coincide.

Source: A. P. Lerner, "The Symmetry between Import and Export Taxes", Economica
3(11):306–313, 1936, https://doi.org/10.2307/2549223. -/
public theorem_wanted lerner_symmetry (Y : Set (ℝ × ℝ)) (hY : Convex ℝ Y) (U : ℝ × ℝ → ℝ)
    (px pm t : ℝ) (hpx : 0 < px) (hpm : 0 < pm) (ht : 0 < t) (y c : ℝ × ℝ) :
    (IsTariffEquilibrium Y U px pm t y c ↔ IsExportTaxEquilibrium Y U px pm t y c) ∧
      px / (1 + t) = 1 / (1 + t) * px ∧ pm = 1 / (1 + t) * ((1 + t) * pm)

/-! ### The sticky-price monetary model -/

/-- **Sticky-price monetary model of a small open economy.** All variables except interest rates
are logarithms. Money market $m - p = -\lambda r + \phi y$, uncovered interest parity
$r = r^* + x$, regressive expectations $x = \theta (\bar e - e)$ and price adjustment
$\dot p = \pi (u + \delta (e - p) - \sigma r + (\gamma - 1) y)$, with
$\lambda, \phi, \delta, \sigma, \pi > 0$ and $\gamma$ real.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
structure StickyPriceModel where
  /-- The interest semi-elasticity of money demand $\lambda$. -/
  lam : ℝ
  /-- The income elasticity of money demand $\phi$. -/
  phi : ℝ
  /-- The response $\delta$ of goods demand to the relative price $e - p$. -/
  delta : ℝ
  /-- The response $\sigma$ of goods demand to the interest rate. -/
  sigma : ℝ
  /-- The speed $\pi$ of price adjustment. -/
  piAdj : ℝ
  /-- The income coefficient $\gamma$ of goods demand. -/
  gamma : ℝ
  /-- $\lambda > 0$. -/
  lam_pos : 0 < lam
  /-- $\phi > 0$. -/
  phi_pos : 0 < phi
  /-- $\delta > 0$. -/
  delta_pos : 0 < delta
  /-- $\sigma > 0$. -/
  sigma_pos : 0 < sigma
  /-- $\pi > 0$. -/
  piAdj_pos : 0 < piAdj

/-- **Long-run price level.** With $r = r^*$ the money market gives
$\bar p = m + \lambda r^* - \phi y$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
def longRunPrice (M : StickyPriceModel) (m y rStar : ℝ) : ℝ :=
  m + M.lam * rStar - M.phi * y

/-- **Long-run exchange rate.** The rest point $\dot p = 0$ gives
$\bar e = \bar p + (\sigma r^* - u - (\gamma - 1) y) / \delta$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
noncomputable def longRunExchangeRate (M : StickyPriceModel) (m y rStar u : ℝ) : ℝ :=
  longRunPrice M m y rStar + (M.sigma * rStar - u - (M.gamma - 1) * y) / M.delta

/-- **Perfect-foresight expectations coefficient.** The coefficient $\theta > 0$ is consistent
with perfect foresight when it equals the actual rate of convergence,
$\theta = \pi (\frac{\delta}{\lambda \theta} + \delta + \frac{\sigma}{\lambda})$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
def IsPerfectForesightRate (M : StickyPriceModel) (θ : ℝ) : Prop :=
  0 < θ ∧ θ = M.piAdj * (M.delta / (M.lam * θ) + M.delta + M.sigma / M.lam)

/-- **Asset-market equilibrium.** With the price level $p$ predetermined, the exchange rate $e$
and interest rate $r$ satisfy the money market $m - p = -\lambda r + \phi y$ and interest parity
with regressive expectations, $r = r^* + \theta (\bar e - e)$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
noncomputable def IsAssetMarketEquilibrium (M : StickyPriceModel) (θ m y rStar u p e r : ℝ) :
    Prop :=
  m - p = -M.lam * r + M.phi * y ∧ r = rStar + θ * (longRunExchangeRate M m y rStar u - e)

/-- **Price path.** $p(t) = \bar p + (p_0 - \bar p) e^{-\theta t}$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
noncomputable def pricePath (M : StickyPriceModel) (θ m y rStar p₀ t : ℝ) : ℝ :=
  longRunPrice M m y rStar + (p₀ - longRunPrice M m y rStar) * Real.exp (-(θ * t))

/-- **Exchange-rate path.** On the asset-market line,
$e(t) = \bar e - (p(t) - \bar p) / (\lambda \theta)$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
noncomputable def exchangeRatePath (M : StickyPriceModel) (θ m y rStar u p₀ t : ℝ) : ℝ :=
  longRunExchangeRate M m y rStar u -
    (pricePath M θ m y rStar p₀ t - longRunPrice M m y rStar) / (M.lam * θ)

/-- **Interest-rate path.** From the money market, $r(t) = (p(t) - m + \phi y) / \lambda$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
noncomputable def interestRatePath (M : StickyPriceModel) (θ m y rStar p₀ t : ℝ) : ℝ :=
  (pricePath M θ m y rStar p₀ t - m + M.phi * y) / M.lam

/-- **Perfect-foresight convergence rate.** The closed form
$\tilde\theta = \frac{\pi}{2}(\delta + \frac{\sigma}{\lambda}) +
\sqrt{\frac{\pi^2}{4}(\delta + \frac{\sigma}{\lambda})^2 + \frac{\pi \delta}{\lambda}}$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
noncomputable def foresightRoot (M : StickyPriceModel) : ℝ :=
  M.piAdj / 2 * (M.delta + M.sigma / M.lam) +
    Real.sqrt (M.piAdj ^ 2 / 4 * (M.delta + M.sigma / M.lam) ^ 2 + M.piAdj * M.delta / M.lam)

/-- **Dornbusch's exchange-rate overshooting theorem.** In the sticky-price monetary model,
$\tilde\theta$ is the unique positive root of
$\theta^2 - \pi(\delta + \frac{\sigma}{\lambda})\theta - \frac{\pi\delta}{\lambda} = 0$, and a
coefficient $\theta$ is consistent with perfect foresight if and only if $\theta = \tilde\theta$.
For an unanticipated permanent increase $dm > 0$ of the money supply with $y$, $r^*$ and $u$
fixed, $d\bar p = d\bar e = dm$; on impact, with $p$ predetermined at its old long-run value
$\bar p_0$, the domestic interest rate falls by $dm / \lambda$ and the exchange rate jumps by
$de = (1 + \frac{1}{\lambda \tilde\theta}) dm > dm$. Afterwards, starting from $\bar p_0$, the
price level $p(t) = \bar p + (\bar p_0 - \bar p) e^{-\tilde\theta t}$ rises strictly toward the
new $\bar p$ and the exchange rate $e(t) = \bar e - (p(t) - \bar p)/(\lambda \tilde\theta)$,
equal to the impact value at $t = 0$, appreciates strictly toward the new $\bar e$. For every
perfect-foresight coefficient and initial price level, these paths and the money-market
interest rate are in asset-market equilibrium, satisfy the price-adjustment equation, and
actual depreciation equals expected depreciation, $\dot e = \tilde\theta (\bar e - e)$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of
Political Economy 84(6):1161–1176, 1976, https://doi.org/10.1086/260506. -/
public theorem_wanted dornbusch_overshooting (M : StickyPriceModel) (y rStar u m₀ dm : ℝ)
    (hdm : 0 < dm) :
    0 < foresightRoot M ∧
      foresightRoot M ^ 2 - M.piAdj * (M.delta + M.sigma / M.lam) * foresightRoot M -
        M.piAdj * M.delta / M.lam = 0 ∧
      (∀ θ : ℝ, IsPerfectForesightRate M θ ↔ θ = foresightRoot M) ∧
      longRunPrice M (m₀ + dm) y rStar - longRunPrice M m₀ y rStar = dm ∧
      longRunExchangeRate M (m₀ + dm) y rStar u - longRunExchangeRate M m₀ y rStar u = dm ∧
      (∀ e r : ℝ, IsAssetMarketEquilibrium M (foresightRoot M) (m₀ + dm) y rStar u
          (longRunPrice M m₀ y rStar) e r →
        r - rStar = -(dm / M.lam) ∧
        e - longRunExchangeRate M m₀ y rStar u = (1 + 1 / (M.lam * foresightRoot M)) * dm ∧
        dm < e - longRunExchangeRate M m₀ y rStar u) ∧
      exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u (longRunPrice M m₀ y rStar) 0 -
          longRunExchangeRate M m₀ y rStar u = (1 + 1 / (M.lam * foresightRoot M)) * dm ∧
      StrictMono (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar)) ∧
      StrictAnti
        (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u (longRunPrice M m₀ y rStar)) ∧
      Filter.Tendsto
        (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar))
        Filter.atTop (nhds (longRunPrice M (m₀ + dm) y rStar)) ∧
      Filter.Tendsto
        (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u (longRunPrice M m₀ y rStar))
        Filter.atTop (nhds (longRunExchangeRate M (m₀ + dm) y rStar u)) ∧
      ∀ θ m p₀ t : ℝ, IsPerfectForesightRate M θ →
        IsAssetMarketEquilibrium M θ m y rStar u (pricePath M θ m y rStar p₀ t)
            (exchangeRatePath M θ m y rStar u p₀ t) (interestRatePath M θ m y rStar p₀ t) ∧
          HasDerivAt (pricePath M θ m y rStar p₀)
            (M.piAdj * (u + M.delta * (exchangeRatePath M θ m y rStar u p₀ t -
              pricePath M θ m y rStar p₀ t) - M.sigma * interestRatePath M θ m y rStar p₀ t +
              (M.gamma - 1) * y)) t ∧
          HasDerivAt (exchangeRatePath M θ m y rStar u p₀)
            (θ * (longRunExchangeRate M m y rStar u - exchangeRatePath M θ m y rStar u p₀ t)) t

end WantedExt.Economics.ClassicalTradeExchangeRateWanted
