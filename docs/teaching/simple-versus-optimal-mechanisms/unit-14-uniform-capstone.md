# Unit 14. Uniform capstone

[Course guide](README.md) · Previous: [Unit 13. Known priors versus competition](unit-13-known-priors-vs-competition.md) · Next: [Unit 15. Frontier: is the worst case for OPT vs AR triangular?](unit-15-frontier-triangular-extremality.md)

## Learning objectives

1. Compute, from the product law of two independent $U[0,1]$ values and the receipt definitions of
   Units 3 and 4 (not from polynomial formulas assumed in advance), the anonymous-price revenue curve,
   the anonymous-reserve revenue curve, and the optimal revenue.
2. Prove optimality over all BIC, interim IR mechanisms with the virtual-surplus bound and an attaining
   mechanism, not only optimality among reserves.
3. State the ordering $\mathrm{AP} < \mathrm{OPT}$ and both ratio conventions exactly.
4. Check every endpoint and every value outside the support.

## Prerequisites

- [Unit 3](unit-03-sale-events-atoms-and-coupling.md) (Proposition 3.1), [Unit 4](unit-04-order-statistics-and-competition-payments.md) (Proposition 4.1), [Unit 6](unit-06-ic-virtual-surplus-and-the-optimal-auction.md) (Theorem 6.1, (6.2), Problem 6.4).

## Notes and worked development

Let $\mu = U[0,1]\otimes U[0,1]$.

**Anonymous price.** By Proposition 3.1 with $\mu_i((-\infty,p)) = \min(\max(p,0),1)$:

$$\mathrm{AP}(p) = \begin{cases} p & p \le 0\\ p(1 - p^2) & 0 \le p \le 1\\ 0 & p \ge 1.\end{cases}$$

On $[0,1]$, $\tfrac{d}{dp}p(1-p^2) = 1 - 3p^2$ vanishes at $p = 1/\sqrt3$, where the value is
$\tfrac{1}{\sqrt3}\cdot\tfrac23 = \tfrac{2}{3\sqrt3} \approx 0.3849$. Endpoints give 0, negative prices
give negative revenue, prices above 1 give 0. So $\mathrm{AP} = \tfrac{2}{3\sqrt3}$, attained only at
$1/\sqrt3$.

**Anonymous reserve.** For $r \in [0,1]$: exactly one value at least $r$ with probability
$2r(1-r)$, paying $r$; both at least $r$ with the minimum having density $2(1-t)$ on $[r,1]$, paying the
minimum. So

$$\mathrm{AR}(r) = 2r^2(1-r) + \int_r^1 2t(1-t)\,dt = 2r^2 - 2r^3 + \tfrac13 - r^2 + \tfrac23r^3 = \frac{1 + 3r^2 - 4r^3}{3}.$$

(The same follows from Proposition 4.1.) $\mathrm{AR}(0) = 1/3$ (no reserve), $\mathrm{AR}(1) = 0$,
$\mathrm{AR}'(r) = 2r - 4r^2$ vanishes at $r = 1/2$, and $\mathrm{AR}(1/2) = \tfrac{1 + 3/4 - 1/2}{3} = \tfrac5{12}$.

**Optimality over all mechanisms.** $\varphi(v) = 2v - 1$. By (6.2), every BIC, interim IR mechanism
earns at most $\mathbb{E}[\max(0, 2\max(v_1,v_2) - 1)] = 5/12$ (Problem 6.4). $\mathrm{AR}(1/2)$
attains it. So $\mathrm{OPT} = 5/12$. This is a statement about all mechanisms; optimizing $r$ alone
would show only that $1/2$ is the best reserve.

**Ordering and ratios.** $\tfrac{2}{3\sqrt3} < \tfrac5{12}$, so $\mathrm{AP} < \mathrm{OPT}$, and

$$\frac{\mathrm{OPT}}{\mathrm{AP}} = \frac{5\sqrt3}{8} \approx 1.0825,\qquad \frac{\mathrm{AP}}{\mathrm{OPT}} = \frac{8}{5\sqrt3} \approx 0.9238.$$

## Boundary examples

1. **The AP price is not the optimal reserve.** $\mathrm{AR}(1/\sqrt3) = \tfrac13\big(2 - \tfrac{4}{3\sqrt3}\big) \approx 0.4101 < 5/12$.
2. **Endpoints.** $\mathrm{AP}(0) = \mathrm{AP}(1) = 0$; $\mathrm{AR}(0) = 1/3$, $\mathrm{AR}(1) = 0$.
3. **Outside the support.** $\mathrm{AP}(p) = p < 0$ for $p < 0$; $\mathrm{AP}(p) = \mathrm{AR}(p) = 0$ for $p > 1$.


## Check the capstone in Lean

The client below asks Lean to check the three realized revenues, the attaining mechanism, and the
ratio over the full admissible class. Its declarations are on `main`: the module
`UniformTwoOptimalRatio` merged with [PR #19203](https://github.com/facebookresearch/atlas-lean/pull/19203) on 2026-12-05, and the block
compiles at the course snapshot of `main`, commit `dba722428ed5e446c35b5882e245a6f97d03cb72`
([link status](README.md#companion-link-status)). With `elan` and `lake` installed, use a checkout at
that commit, run `lake exe cache get` and then
`lake build MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalRatio`. Save the block as
`UniformCapstone.lean` in that checkout and run `lake env lean UniformCapstone.lean`. A successful
check exits with zero. As a negative control, replace `5 / 12` by `1 / 3` in the `IsGreatest`
example: the no-reserve auction is admissible, but does not attain the maximum.

```lean
import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalRatio

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

local notation "μ₂" => Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)

-- Changing the reserve, prior, mechanism, or the claimed revenue can invalidate these examples.
example : (∫ b, reserveReceipt 0 b ∂μ₂) = 1 / 3 := uniformTwoReserveRevenue_zero
example : (∫ b, anonymousReceipt (1 / Real.sqrt 3) b ∂μ₂) = 2 / (3 * Real.sqrt 3) :=
  uniformTwo_anonymousRevenue_at_optimal_price
example : (∫ b, reserveReceipt (1 / 2) b ∂μ₂) = 5 / 12 := uniformTwoReserveRevenue_half
example : IsGreatest {R | ∃ p x, IsUniformTwoAdmissible p x ∧ ∫ t, ∑ i, x t i ∂μ₂ = R}
    (5 / 12) := uniformTwo_optimalRevenue
example : sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧ ∫ t, ∑ i, x t i ∂μ₂ = R} /
    sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂μ₂) '' Ici 0) = 5 * Real.sqrt 3 / 8 :=
  uniformTwo_sSup_optimal_div_sSup_anonymous
```

## Problems

**14.1 (short).** Compute $\mathrm{AP}(1/2)$, $\mathrm{AR}(1/2)$ and $\mathrm{AR}(0)$.

**14.2 (short).** Find the reserve maximizing $\mathrm{AR}$ and the price maximizing $\mathrm{AP}$, and show
they differ.

**14.3 (proof).** Derive $\mathrm{AP}(p)$ on all of $\mathbb{R}$ from Proposition 3.1 and $\mathrm{AR}(r)$
on $[0,1]$ from the receipt definition.

**14.4 (proof).** Prove $\mathrm{OPT} = 5/12$ over all BIC, interim IR mechanisms.

**14.5 (higher level).** Repeat the capstone for $U[0,1]\otimes U[0,2]$: compute $\mathrm{AP}$ and show that
$\mathrm{AR}$ with the best anonymous reserve is not optimal, by computing the optimal auction's reserves.

## Worked solutions

**14.1.** $\mathrm{AP}(1/2) = \tfrac12\cdot\tfrac34 = \tfrac38$; $\mathrm{AR}(1/2) = \tfrac5{12}$; $\mathrm{AR}(0) = \tfrac13$.

**14.2.** $\mathrm{AR}$ at $r = 1/2$; $\mathrm{AP}$ at $p = 1/\sqrt3 \approx 0.577$.

**14.3, 14.4.** Above.

**14.5.** Here $\Pr(v_1 < p) = \min(p,1)$ and $\Pr(v_2 < p) = p/2$ for $p \in [0,2]$.

*AP.* For $p \in [0,1]$, $\mathrm{AP}(p) = p(1 - p^2/2)$, with derivative $1 - \tfrac32p^2$: increasing
on $[0, \sqrt{2/3}]$, decreasing on $[\sqrt{2/3}, 1]$, maximum $\sqrt{2/3}\cdot\tfrac23 = \tfrac{2\sqrt6}{9} \approx 0.5443$.
For $p \in [1,2]$, $\mathrm{AP}(p) = p(1 - p/2)$, decreasing, at most $1/2$. For $p > 2$ it is 0. So
$\mathrm{AP} = \tfrac{2\sqrt6}{9}$, at $p = \sqrt{2/3}$.

*OPT.* $\varphi_1(v) = 2v - 1$ and $\varphi_2(v) = v - \frac{1 - v/2}{1/2} = 2v - 2$, so the reserves are
$1/2$ and $1$, and the item goes to the larger nonnegative virtual value, not always to the larger
value (at $v_1 = 0.9$, $v_2 = 1.3$ bidder 1 wins since $0.8 > 0.6$). By (6.2) with equality,
$\mathrm{OPT} = \mathbb{E}[W]$ with $W = \max(0, \varphi_1(v_1), \varphi_2(v_2))$, and
$\mathbb{E}[W] = \int_0^\infty \Pr(W > t)\,dt$. For $t \in [0,1]$:
$\Pr(\varphi_1 \le t) = \tfrac{1+t}{2}$ and $\Pr(\varphi_2 \le t) = \tfrac{2+t}{4}$, so
$\Pr(W > t) = 1 - \tfrac{(1+t)(2+t)}{8}$. For $t \in [1,2]$, $\varphi_1 \le 1 \le t$ and
$\Pr(W > t) = 1 - \tfrac{2+t}{4}$. Then
$\int_0^1 \big(1 - \tfrac{2 + 3t + t^2}{8}\big)dt = 1 - \tfrac{23/6}{8} = \tfrac{25}{48}$ and
$\int_1^2 \tfrac{2-t}{4}\,dt = \tfrac18 = \tfrac{6}{48}$: $\mathrm{OPT} = \tfrac{31}{48} \approx 0.6458$.

*AR.* For $r \in [0,1]$, Proposition 4.1 gives
$\mathrm{AR}(r) = r(1 - r^2/2) + \int_r^1 (1-t)(1 - t/2)\,dt$, whose derivative is
$1 - \tfrac32r^2 - (1-r)(1 - \tfrac r2) = \tfrac32 r - 2r^2$, zero at $r = 3/4$, with value
$\tfrac34\cdot\tfrac{23}{32} + \big[t - \tfrac34t^2 + \tfrac{t^3}{6}\big]_{3/4}^{1} = \tfrac{69}{128} + \tfrac{7}{384} = \tfrac{107}{192} \approx 0.5573$.
For $r \in [1,2]$ only bidder 2 can buy and $\mathrm{AR}(r) = r(1 - r/2) \le \tfrac12$.

So $\mathrm{AP} = \tfrac{2\sqrt6}{9} < \mathrm{AR} = \tfrac{107}{192} < \mathrm{OPT} = \tfrac{31}{48}$: with
asymmetric bidders no anonymous reserve is optimal.

## Lean cross-references (ATLAS at `94ece870`)

Each step of the capstone against the declarations it uses; every hypothesis listed is satisfied
by $f_i = 1$ on $[a_i, b_i] = [0,1]$.

| Step | Declaration | Hypotheses met here |
|---|---|---|
| the prior | `S.valueLaw`, `S.isProbabilityMeasure_valueLaw` | $a_i < b_i$, density continuous, positive, integral 1 |
| $\varphi(v) = 2v - 1$ | `S.virtualValue`, `S.virtualValue_mul_density` | $f \ne 0$ on $[0,1]$ |
| revenue = virtual surplus | `S.integral_sum_payment_eq` | finite index, measurable $[0,1]$-valued allocation, integrable payments and slices, BIC interim rules |
| the attaining rule is monotone | `MD.monotone_allocation_of_monotone_virtualValue` | $\varphi$ monotone; tie rule on virtual values |
| second-highest value | root `vickreyPrice`; `MD.QuasilinearMechanism.vickrey_isDSIC` | $n = 2$ |
| law of the minimum, density $2(1-t)$ | `ProbabilityTheory.hasLaw_orderStatistic_betaMeasure` (index 0, $\mathrm{Beta}(1,2)$) | independent, measurable, uniform on $[0,1]$ |
| one-bidder sanity case ($n = 1$, price $1/2$, revenue $1/4$) | `S.integral_postedPricePayment_mul_density`, `S.integral_payment_mul_density_le_postedPrice` | $r = 1/2 \in [0,1]$; $\varphi \le 0$ below, $\ge 0$ above |

The posted-price declarations sell on $r < t$; for these atomless laws that agrees with the
ties-buy receipt of Unit 3 almost surely.

### Companion proofs

The following links identify exact source revisions. Each item gives the status of its pull
request on 2026-12-05 ([link status](README.md#companion-link-status)); an open pull request is linked at a specific revision, not as evidence that its results have
landed. Read each theorem with its stated hypotheses.

- [UniformTwoPostedPrice](https://github.com/facebookresearch/atlas-lean/blob/dba722428ed5e446c35b5882e245a6f97d03cb72/MathlibExt/GameTheory/MechanismDesign/UniformTwoPostedPrice.lean) ([PR #19110](https://github.com/facebookresearch/atlas-lean/pull/19110), merged into `main` on 2026-12-05 as commit `64da8665`; the link is the course snapshot of `main`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_anonymousRevenue`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_anonymousRevenue_at_optimal_price`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_anonymousRevenue_isGreatest`. This covers the price, its realized expectation and the maximum over all nonnegative offers.
- [UniformTwoReserve](https://github.com/facebookresearch/atlas-lean/blob/dba722428ed5e446c35b5882e245a6f97d03cb72/MathlibExt/GameTheory/MechanismDesign/UniformTwoReserve.lean) ([PR #19117](https://github.com/facebookresearch/atlas-lean/pull/19117), merged into `main` on 2026-12-04 as commit `8e1289d5`; the link is the course snapshot of `main`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_vickreyPrice_uniformTwo`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwoReserveRevenue_half`. This covers no reserve and reserve one half.
- [UniformTwoOptimalAuction](https://github.com/facebookresearch/atlas-lean/blob/dba722428ed5e446c35b5882e245a6f97d03cb72/MathlibExt/GameTheory/MechanismDesign/UniformTwoOptimalAuction.lean) ([PR #19196](https://github.com/facebookresearch/atlas-lean/pull/19196), merged into `main` on 2026-12-05 as commit `af04142d`; the link is the course snapshot of `main`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_optimalRevenue`. This covers attainment over all admissible BIC/interim-IR mechanisms, not just reserves.
- [UniformTwoOptimalRatio](https://github.com/facebookresearch/atlas-lean/blob/dba722428ed5e446c35b5882e245a6f97d03cb72/MathlibExt/GameTheory/MechanismDesign/UniformTwoOptimalRatio.lean) ([PR #19203](https://github.com/facebookresearch/atlas-lean/pull/19203), merged into `main` on 2026-12-05 as commit `b3b9c3e4`; the link is the course snapshot of `main`): `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sSup_optimal_div_sSup_anonymous`, `MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sSup_anonymous_div_sSup_optimal`. This covers the two nonzero-denominator benchmark ratios.
