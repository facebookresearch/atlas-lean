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

set_option autoImplicit false

namespace WantedExt.Economics.ClassicalTradeExchangeRateWanted

/-! ### The Heckscher–Ohlin model -/

-- Unit cost of a production function f at factor prices (w, r):
-- the infimum of w L + r K over K, L ≥ 0 with f(K, L) ≥ 1.
private noncomputable def unitCost (f : ℝ → ℝ → ℝ) (w r : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ 1 ≤ f K L ∧ z = w * L + r * K}

-- Cost-minimizing unit input requirements: at all w, r > 0, capital input ≥ 0, labor input > 0,
-- at least one unit of output, and cost exactly the unit cost.
private def IsUnitInputRequirement (f : ℝ → ℝ → ℝ) (aK aL : ℝ → ℝ → ℝ) : Prop :=
  ∀ w r : ℝ, 0 < w → 0 < r →
    0 ≤ aK w r ∧ 0 < aL w r ∧ 1 ≤ f (aK w r) (aL w r) ∧
      w * aL w r + r * aK w r = unitCost f w r

-- Heckscher–Ohlin technology: production functions of goods 1 and 2 (indices 0 and 1) shared by
-- both countries, their unit input requirements, and the standing assumptions on them.
private structure HOTechnology where
  -- production function of good i
  f : Fin 2 → ℝ → ℝ → ℝ
  -- cost-minimizing capital input per unit of good i
  aK : Fin 2 → ℝ → ℝ → ℝ
  -- cost-minimizing labor input per unit of good i
  aL : Fin 2 → ℝ → ℝ → ℝ
  -- nondecreasing in both inputs
  mono : ∀ (i : Fin 2) (K K' L L' : ℝ), 0 ≤ K → 0 ≤ L → K ≤ K' → L ≤ L' →
    f i K L ≤ f i K' L'
  -- homogeneous of degree one
  homog : ∀ (i : Fin 2) (t K L : ℝ), 0 < t → 0 ≤ K → 0 ≤ L →
    f i (t * K) (t * L) = t * f i K L
  -- strictly quasi-concave on the positive quadrant
  strictQuasiconcave : ∀ (i : Fin 2) (K L K' L' s : ℝ), 0 < K → 0 < L → 0 < K' → 0 < L' →
    (K, L) ≠ (K', L') → 0 < s → s < 1 →
      min (f i K L) (f i K' L') < f i (s * K + (1 - s) * K') (s * L + (1 - s) * L')
  -- the input functions are cost-minimizing unit input requirements
  unitInput : ∀ i : Fin 2, IsUnitInputRequirement (f i) (aK i) (aL i)
  -- good 1 is capital intensive at all factor prices (no factor-intensity reversals)
  capitalIntensive : ∀ w r : ℝ, 0 < w → 0 < r →
    aK 1 w r * aL 0 w r < aK 0 w r * aL 1 w r

-- The bundle D ≥ 0 maximizes V over the budget set {x ≥ 0 : p₁ x₁ + p₂ x₂ ≤ I}.
private def IsUtilityMaximizer (V : ℝ × ℝ → ℝ) (p₁ p₂ I : ℝ) (D : ℝ × ℝ) : Prop :=
  0 ≤ D.1 ∧ 0 ≤ D.2 ∧ p₁ * D.1 + p₂ * D.2 ≤ I ∧
    ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → p₁ * x.1 + p₂ * x.2 ≤ I → V x ≤ V D

-- Production side of a competitive equilibrium of one country (the competition conditions):
-- positive factor prices, nonnegative outputs, zero profit for goods produced, no positive
-- profit for any good, and factor-market clearing.
private def IsProductionEquilibrium (T : HOTechnology) (K L p₁ p₂ w r : ℝ) (y : ℝ × ℝ) :
    Prop :=
  0 < w ∧ 0 < r ∧ 0 ≤ y.1 ∧ 0 ≤ y.2 ∧
    p₁ ≤ unitCost (T.f 0) w r ∧ p₂ ≤ unitCost (T.f 1) w r ∧
    (0 < y.1 → p₁ = unitCost (T.f 0) w r) ∧ (0 < y.2 → p₂ = unitCost (T.f 1) w r) ∧
    T.aL 0 w r * y.1 + T.aL 1 w r * y.2 = L ∧ T.aK 0 w r * y.1 + T.aK 1 w r * y.2 = K

-- Competitive equilibrium of one country: production side plus utility-maximizing demand at
-- income w L + r K.
private def IsCountryEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ) (K L p₁ p₂ w r : ℝ)
    (y D : ℝ × ℝ) : Prop :=
  IsProductionEquilibrium T K L p₁ p₂ w r y ∧ IsUtilityMaximizer V p₁ p₂ (w * L + r * K) D

-- Autarky equilibrium: country equilibrium with own goods markets clearing, D = y.
private def IsAutarkyEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ) (K L p₁ p₂ w r : ℝ)
    (y : ℝ × ℝ) : Prop :=
  IsCountryEquilibrium T V K L p₁ p₂ w r y y

-- Free-trade equilibrium: both countries in equilibrium at common goods prices, world markets
-- for both goods clear.
private def IsFreeTradeEquilibrium (T : HOTechnology) (V : ℝ × ℝ → ℝ)
    (KH LH KF LF p₁ p₂ wH rH wF rF : ℝ) (yH yF DH DF : ℝ × ℝ) : Prop :=
  IsCountryEquilibrium T V KH LH p₁ p₂ wH rH yH DH ∧
    IsCountryEquilibrium T V KF LF p₁ p₂ wF rF yF DF ∧
    DH.1 + DF.1 = yH.1 + yF.1 ∧ DH.2 + DF.2 = yH.2 + yF.2

/-- **Heckscher–Ohlin trade theorem.**

Two countries $H$ and $F$ produce goods $1$ and $2$ from capital and labor with common
production functions $f_1, f_2 : \mathbb{R}^2 \to \mathbb{R}$, where $f_i(K, L)$ is the output
of good $i$ from capital $K$ and labor $L$. Each $f_i$ is nondecreasing in both inputs on the
nonnegative quadrant, homogeneous of degree one ($f_i(tK, tL) = t f_i(K, L)$ for $t > 0$ and
$K, L \ge 0$), and strictly quasi-concave on the open positive quadrant (for distinct positive
input pairs and $0 < s < 1$, the output at the convex combination with weight $s$ strictly
exceeds the smaller of the two outputs). The unit cost of good $i$ at wage $w$ and rental $r$ is
$c_i(w, r) = \inf \{ wL + rK : K, L \ge 0,\ f_i(K, L) \ge 1 \}$. The functions
$a_{Ki}(w, r)$ and $a_{Li}(w, r)$ are cost-minimizing unit input requirements: for all
$w, r > 0$ one has $a_{Ki} \ge 0$, $a_{Li} > 0$, $f_i(a_{Ki}, a_{Li}) \ge 1$ and
$w a_{Li} + r a_{Ki} = c_i(w, r)$. Good $1$ is capital intensive with no factor-intensity
reversals: $a_{K2} a_{L1} < a_{K1} a_{L2}$ for all $w, r > 0$.

A country with endowment $(K, L)$ is in competitive equilibrium at goods prices $(p_1, p_2)$
with factor prices $(w, r)$, outputs $y = (y_1, y_2)$ and demand $D = (D_1, D_2)$ when
$w, r > 0$, $y_1, y_2 \ge 0$, $p_i \le c_i(w, r)$ for both goods with equality whenever
$y_i > 0$, factor markets clear,
$a_{L1} y_1 + a_{L2} y_2 = L$ and $a_{K1} y_1 + a_{K2} y_2 = K$, and $D$ maximizes the common
utility $V : \mathbb{R}^2 \to \mathbb{R}$ over bundles $x \ge 0$ with
$p_1 x_1 + p_2 x_2 \le wL + rK$ (with $D \ge 0$ inside this budget set). An autarky equilibrium
is a competitive equilibrium with $D = y$. A free-trade equilibrium at prices $(q_1, q_2)$ is a
pair of competitive equilibria of $H$ and $F$ at these common prices, each with its own factor
prices, outputs $z^H, z^F$ and demands $D^H, D^F$, with $D^H_i + D^F_i = z^H_i + z^F_i$ for
$i = 1, 2$.

Let $\rho : \mathbb{R} \to \mathbb{R}$ be strictly decreasing on $(0, \infty)$, and assume that
whenever $p_1, p_2, I > 0$ and $D$ maximizes $V$ over the budget set at prices $(p_1, p_2)$ and
income $I$, then $p_1 D_1 + p_2 D_2 = I$, $D_2 > 0$ and $D_1 = \rho(p_1 / p_2) D_2$. Let the
endowments satisfy $K^H, L^H, K^F, L^F > 0$ and $K^F L^H < K^H L^F$, so $H$ is capital abundant
in the physical sense. Let $(p^H_1, p^H_2, w^H, r^H, y^H)$ and $(p^F_1, p^F_2, w^F, r^F, y^F)$
be autarky equilibria of $H$ and $F$ with $y^H_1, y^H_2, y^F_1, y^F_2 > 0$.

Then $p^H_1 / p^H_2 < p^F_1 / p^F_2$ and $r^H / w^H < r^F / w^F$ (so $H$ is also capital
abundant in the price sense), and in every free-trade equilibrium at prices $q_1, q_2 > 0$ with
$z^H_1, z^H_2, z^F_1, z^F_2 > 0$, country $H$ exports good $1$ and imports good $2$:
$z^H_1 - D^H_1 > 0$ and $z^H_2 - D^H_2 < 0$.

Sources: Ronald W. Jones, "Trade Theory and Factor Intensities: An Interpretative Essay", in
E. Kwan Choi and James Harrigan (eds.), Handbook of International Trade, Blackwell, 2003,
Chapter 1, Section 1.1 (The Four Core Theorems), pp. 6–7 (not read; unverified), crediting
Ronald W. Jones, "Factor Proportions and the Heckscher-Ohlin Theorem", The Review of Economic
Studies 24(1), 1956, https://doi.org/10.2307/2296232 (not read; unverified). -/
public theorem_wanted heckscherOhlin_tradePattern (T : HOTechnology) (V : ℝ × ℝ → ℝ)
    (ρ : ℝ → ℝ) (hρ : StrictAntiOn ρ (Set.Ioi 0))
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

/-- **Samuelson's factor-price equalization theorem.**

Two countries $H$ and $F$ share production functions $f_1, f_2 : \mathbb{R}^2 \to \mathbb{R}$
for goods $1$ and $2$, where $f_i(K, L)$ is the output from capital $K$ and labor $L$. Each
$f_i$ is nondecreasing in both inputs on the nonnegative quadrant, homogeneous of degree one,
and strictly quasi-concave on the open positive quadrant. The unit cost of good $i$ at wage $w$
and rental $r$ is $c_i(w, r) = \inf \{ wL + rK : K, L \ge 0,\ f_i(K, L) \ge 1 \}$, and
$a_{Ki}(w, r)$, $a_{Li}(w, r)$ are cost-minimizing unit input requirements: for all $w, r > 0$,
$a_{Ki} \ge 0$, $a_{Li} > 0$, $f_i(a_{Ki}, a_{Li}) \ge 1$ and
$w a_{Li} + r a_{Ki} = c_i(w, r)$. Good $1$ is capital intensive with no factor-intensity
reversals: $a_{K2} a_{L1} < a_{K1} a_{L2}$ for all $w, r > 0$.

Both countries face the same goods prices $(p_1, p_2)$. Country $H$, with endowment
$(K^H, L^H)$, factor prices $(w^H, r^H)$ and outputs $y^H$, satisfies the competitive conditions
$w^H, r^H > 0$, $y^H_1, y^H_2 \ge 0$, $p_i \le c_i(w^H, r^H)$ for both goods with equality
whenever $y^H_i > 0$, and full employment
$a_{L1} y^H_1 + a_{L2} y^H_2 = L^H$, $a_{K1} y^H_1 + a_{K2} y^H_2 = K^H$, with all input
requirements evaluated at $(w^H, r^H)$; country $F$ satisfies the same conditions with its own
endowment $(K^F, L^F)$, factor prices $(w^F, r^F)$ and outputs $y^F$. Both countries are
incompletely specialized: $y^H_1, y^H_2, y^F_1, y^F_2 > 0$.

Then $w^H = w^F$ and $r^H = r^F$.

Source: Paul A. Samuelson, "International Trade and the Equalisation of Factor Prices",
The Economic Journal 58(230), 1948, https://doi.org/10.2307/2225933, Section VIII (Proof of
factor-price equalisation), beginning on p. 172 (not read; unverified). -/
public theorem_wanted samuelson_factorPriceEqualization (T : HOTechnology)
    (KH LH KF LF p₁ p₂ wH rH wF rF : ℝ) (yH yF : ℝ × ℝ)
    (hH : IsProductionEquilibrium T KH LH p₁ p₂ wH rH yH)
    (hF : IsProductionEquilibrium T KF LF p₁ p₂ wF rF yF)
    (hincH : 0 < yH.1 ∧ 0 < yH.2) (hincF : 0 < yF.1 ∧ 0 < yF.2) :
    wH = wF ∧ rH = rF

/-! ### The two-good trade model with border taxes -/

-- Competitive equilibrium at world prices (px, pm), domestic prices (qx, qm) and lump-sum
-- revenue T: profit-maximizing production in Y, utility-maximizing consumption on the budget
-- set, and balanced trade at world prices.
private def IsBorderTaxEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm qx qm T : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  y ∈ Y ∧ (∀ y' ∈ Y, qx * y'.1 + qm * y'.2 ≤ qx * y.1 + qm * y.2) ∧
    0 ≤ c.1 ∧ 0 ≤ c.2 ∧ qx * c.1 + qm * c.2 ≤ qx * y.1 + qm * y.2 + T ∧
    (∀ c' : ℝ × ℝ, 0 ≤ c'.1 → 0 ≤ c'.2 → qx * c'.1 + qm * c'.2 ≤ qx * y.1 + qm * y.2 + T →
      U c' ≤ U c) ∧
    px * (y.1 - c.1) = pm * (c.2 - y.2)

-- Equilibrium under an ad valorem import tariff at rate t.
private def IsTariffEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm t : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  IsBorderTaxEquilibrium Y U px pm px ((1 + t) * pm) (t * pm * (c.2 - y.2)) y c

-- Equilibrium under an ad valorem export tax at rate t.
private def IsExportTaxEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm t : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  IsBorderTaxEquilibrium Y U px pm (px / (1 + t)) pm (t / (1 + t) * px * (y.1 - c.1)) y c

/-- **Lerner's symmetry theorem.**

An economy produces and consumes an exportable good $x$ and an importable good $m$. Let
$Y \subseteq \mathbb{R}^2$ be its set of production plans, $U : \mathbb{R}^2 \to \mathbb{R}$
the utility of a representative consumer, $p^*_x, p^*_m$ given world prices and $t > 0$ a tax
rate. At domestic prices $(q_x, q_m)$ and lump-sum revenue $T$, a production plan
$y = (y_x, y_m)$ and a consumption bundle $c = (c_x, c_m)$ form a border-tax equilibrium when
$y \in Y$ maximizes $q_x y'_x + q_m y'_m$ over $y' \in Y$; $c \ge 0$ satisfies
$q_x c_x + q_m c_m \le q_x y_x + q_m y_m + T$ and maximizes $U$ over all bundles $c' \ge 0$
satisfying the same budget inequality; and trade is balanced at world prices,
$p^*_x (y_x - c_x) = p^*_m (c_m - y_m)$. They form an equilibrium under the import tariff at
rate $t$ when this holds with $(q_x, q_m) = (p^*_x, (1 + t) p^*_m)$ and
$T = t p^*_m (c_m - y_m)$, and an equilibrium under the export tax at rate $t$ when it holds
with $(q_x, q_m) = (p^*_x / (1 + t), p^*_m)$ and $T = \frac{t}{1 + t} p^*_x (y_x - c_x)$.

Then $(y, c)$ is an equilibrium under the import tariff at rate $t$ if and only if it is an
equilibrium under the export tax at rate $t$, and the export-tax domestic prices are the tariff
domestic prices scaled by $1 / (1 + t)$:
$p^*_x / (1 + t) = \frac{1}{1 + t} p^*_x$ and $p^*_m = \frac{1}{1 + t} (1 + t) p^*_m$.

Sources: Arnaud Costinot and Iván Werning, "The Lerner Symmetry Theorem: Generalizations and
Qualifications", NBER Working Paper 23427, 2017, https://www.nber.org/papers/w23427,
Section 2.2 (A General Lerner Symmetry Theorem) (not read; unverified), crediting A. P. Lerner,
"The Symmetry between Import and Export Taxes", Economica 3(11), 1936,
https://doi.org/10.2307/2549223 (not read; unverified). -/
public theorem_wanted lerner_symmetry (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ)
    (px pm t : ℝ) (ht : 0 < t) (y c : ℝ × ℝ) :
    (IsTariffEquilibrium Y U px pm t y c ↔ IsExportTaxEquilibrium Y U px pm t y c) ∧
      px / (1 + t) = 1 / (1 + t) * px ∧ pm = 1 / (1 + t) * ((1 + t) * pm)

/-! ### The sticky-price monetary model -/

-- Parameters of the sticky-price monetary model of a small open economy.
private structure StickyPriceModel where
  -- interest semi-elasticity of money demand
  lam : ℝ
  -- income elasticity of money demand
  phi : ℝ
  -- response of goods demand to the relative price e - p
  delta : ℝ
  -- response of goods demand to the interest rate
  sigma : ℝ
  -- speed of price adjustment
  piAdj : ℝ
  -- income coefficient of goods demand
  gamma : ℝ
  lam_pos : 0 < lam
  phi_pos : 0 < phi
  delta_pos : 0 < delta
  sigma_pos : 0 < sigma
  piAdj_pos : 0 < piAdj

-- Long-run price level m + λ r* - φ y.
private def longRunPrice (M : StickyPriceModel) (m y rStar : ℝ) : ℝ :=
  m + M.lam * rStar - M.phi * y

-- Long-run exchange rate: long-run price plus (σ r* - u - (γ - 1) y) / δ.
private noncomputable def longRunExchangeRate (M : StickyPriceModel) (m y rStar u : ℝ) : ℝ :=
  longRunPrice M m y rStar + (M.sigma * rStar - u - (M.gamma - 1) * y) / M.delta

-- Perfect-foresight expectations coefficient: θ > 0 equal to the implied convergence rate.
private def IsPerfectForesightRate (M : StickyPriceModel) (θ : ℝ) : Prop :=
  0 < θ ∧ θ = M.piAdj * (M.delta / (M.lam * θ) + M.delta + M.sigma / M.lam)

-- Asset-market equilibrium at predetermined price p: money market and interest parity with
-- regressive expectations.
private noncomputable def IsAssetMarketEquilibrium (M : StickyPriceModel)
    (θ m y rStar u p e r : ℝ) : Prop :=
  m - p = -M.lam * r + M.phi * y ∧ r = rStar + θ * (longRunExchangeRate M m y rStar u - e)

-- Price path p̄ + (p₀ - p̄) exp(-θ t).
private noncomputable def pricePath (M : StickyPriceModel) (θ m y rStar p₀ t : ℝ) : ℝ :=
  longRunPrice M m y rStar + (p₀ - longRunPrice M m y rStar) * Real.exp (-(θ * t))

-- Exchange-rate path on the asset-market line, ē - (p(t) - p̄) / (λ θ).
private noncomputable def exchangeRatePath (M : StickyPriceModel) (θ m y rStar u p₀ t : ℝ) :
    ℝ :=
  longRunExchangeRate M m y rStar u -
    (pricePath M θ m y rStar p₀ t - longRunPrice M m y rStar) / (M.lam * θ)

-- Interest-rate path from the money market, (p(t) - m + φ y) / λ.
private noncomputable def interestRatePath (M : StickyPriceModel) (θ m y rStar p₀ t : ℝ) : ℝ :=
  (pricePath M θ m y rStar p₀ t - m + M.phi * y) / M.lam

-- Closed form of the perfect-foresight convergence rate.
private noncomputable def foresightRoot (M : StickyPriceModel) : ℝ :=
  M.piAdj / 2 * (M.delta + M.sigma / M.lam) +
    Real.sqrt (M.piAdj ^ 2 / 4 * (M.delta + M.sigma / M.lam) ^ 2 + M.piAdj * M.delta / M.lam)

/-- **Dornbusch's exchange-rate overshooting theorem.**

In the sticky-price monetary model of a small open economy, all variables except interest rates
are logarithms: $e$ is the exchange rate, $p$ the price level, $m$ the money supply, $y$ fixed
output, $u$ a demand shift, $r$ the domestic and $r^*$ the foreign interest rate. The
parameters satisfy $\lambda, \phi, \delta, \sigma, \pi > 0$, and $\gamma$ is real. For money
supply $m$, the long-run price level is $\bar p(m) = m + \lambda r^* - \phi y$ and the long-run
exchange rate is $\bar e(m) = \bar p(m) + (\sigma r^* - u - (\gamma - 1) y) / \delta$. A
coefficient $\theta$ is consistent with perfect foresight when $\theta > 0$ and
$\theta = \pi \big( \frac{\delta}{\lambda \theta} + \delta + \frac{\sigma}{\lambda} \big)$. At
money supply $m$, expectations coefficient $\theta$ and predetermined price level $p$, a pair
$(e, r)$ is in asset-market equilibrium when $m - p = -\lambda r + \phi y$ and
$r = r^* + \theta (\bar e(m) - e)$. Let
$\tilde\theta = \frac{\pi}{2} \big( \delta + \frac{\sigma}{\lambda} \big) +
\sqrt{\frac{\pi^2}{4} \big( \delta + \frac{\sigma}{\lambda} \big)^2 + \frac{\pi \delta}{\lambda}}$.

Fix $y$, $r^*$, $u$, an initial money supply $m_0$, and a permanent increase $dm > 0$; write
$m_1 = m_0 + dm$, $\bar p_0 = \bar p(m_0)$, $\bar e_0 = \bar e(m_0)$, $\bar p_1 = \bar p(m_1)$
and $\bar e_1 = \bar e(m_1)$. After the shock, the price path is
$p(t) = \bar p_1 + (\bar p_0 - \bar p_1) e^{-\tilde\theta t}$, the exchange-rate path is
$e(t) = \bar e_1 - (p(t) - \bar p_1) / (\lambda \tilde\theta)$, and the interest-rate path is
$r(t) = (p(t) - m_1 + \phi y) / \lambda$.

Then:

1. a coefficient $\theta$ is consistent with perfect foresight if and only if
   $\theta = \tilde\theta$;
2. $\bar p_1 - \bar p_0 = dm$ and $\bar e_1 - \bar e_0 = dm$;
3. on impact, every pair $(e, r)$ in asset-market equilibrium at money supply $m_1$,
   coefficient $\tilde\theta$ and price level $\bar p_0$ satisfies $r - r^* = -dm / \lambda$,
   $e - \bar e_0 = \big( 1 + \frac{1}{\lambda \tilde\theta} \big) dm$ and $e - \bar e_0 > dm$;
4. the price path $p$ is strictly increasing in $t$ and tends to $\bar p_1$ as
   $t \to \infty$, and the exchange-rate path $e$ is strictly decreasing in $t$ and tends to
   $\bar e_1$;
5. for every real $t$, the pair $(e(t), r(t))$ is in asset-market equilibrium at money supply
   $m_1$, coefficient $\tilde\theta$ and price level $p(t)$; the derivative of the price path is
   $\dot p(t) = \pi \big( u + \delta (e(t) - p(t)) - \sigma r(t) + (\gamma - 1) y \big)$; and
   the derivative of the exchange-rate path is $\dot e(t) = \tilde\theta (\bar e_1 - e(t))$.

Source: Rudiger Dornbusch, "Expectations and Exchange Rate Dynamics", Journal of Political
Economy 84(6), 1976, https://doi.org/10.1086/260506, Section III, equations (14)–(15) (the
perfect-foresight rate), and Section IV, equations (16)–(17) (the impact effect)
(not read; unverified). -/
public theorem_wanted dornbusch_overshooting (M : StickyPriceModel) (y rStar u m₀ dm : ℝ)
    (hdm : 0 < dm) :
    (∀ θ : ℝ, IsPerfectForesightRate M θ ↔ θ = foresightRoot M) ∧
      longRunPrice M (m₀ + dm) y rStar - longRunPrice M m₀ y rStar = dm ∧
      longRunExchangeRate M (m₀ + dm) y rStar u - longRunExchangeRate M m₀ y rStar u = dm ∧
      (∀ e r : ℝ, IsAssetMarketEquilibrium M (foresightRoot M) (m₀ + dm) y rStar u
          (longRunPrice M m₀ y rStar) e r →
        r - rStar = -(dm / M.lam) ∧
        e - longRunExchangeRate M m₀ y rStar u = (1 + 1 / (M.lam * foresightRoot M)) * dm ∧
        dm < e - longRunExchangeRate M m₀ y rStar u) ∧
      StrictMono (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar)) ∧
      Filter.Tendsto
        (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar))
        Filter.atTop (nhds (longRunPrice M (m₀ + dm) y rStar)) ∧
      StrictAnti
        (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u (longRunPrice M m₀ y rStar)) ∧
      Filter.Tendsto
        (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u (longRunPrice M m₀ y rStar))
        Filter.atTop (nhds (longRunExchangeRate M (m₀ + dm) y rStar u)) ∧
      ∀ t : ℝ,
        IsAssetMarketEquilibrium M (foresightRoot M) (m₀ + dm) y rStar u
            (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar) t)
            (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u
              (longRunPrice M m₀ y rStar) t)
            (interestRatePath M (foresightRoot M) (m₀ + dm) y rStar
              (longRunPrice M m₀ y rStar) t) ∧
          HasDerivAt
            (pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar))
            (M.piAdj * (u + M.delta *
              (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u
                  (longRunPrice M m₀ y rStar) t -
                pricePath M (foresightRoot M) (m₀ + dm) y rStar (longRunPrice M m₀ y rStar) t) -
              M.sigma * interestRatePath M (foresightRoot M) (m₀ + dm) y rStar
                (longRunPrice M m₀ y rStar) t +
              (M.gamma - 1) * y)) t ∧
          HasDerivAt
            (exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u
              (longRunPrice M m₀ y rStar))
            (foresightRoot M * (longRunExchangeRate M (m₀ + dm) y rStar u -
              exchangeRatePath M (foresightRoot M) (m₀ + dm) y rStar u
                (longRunPrice M m₀ y rStar) t)) t

end WantedExt.Economics.ClassicalTradeExchangeRateWanted
