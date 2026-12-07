# Unit 9. Hartline–Roughgarden: anonymous reserves and monopoly reserves

[Course guide](README.md) · Previous: [Unit 8. A constructive constant-factor bound for anonymous pricing](unit-08-constructive-ap-bound.md) · Next: [Unit 10. The sharp ex ante bound](unit-10-sharp-ex-ante-bound.md)

## Learning objectives

1. State HR's single-item results precisely: Theorem 5.1 (anonymous reserve, factor 4, independent
   regular values) and the single-item case of Theorem 3.7 (monopoly reserves, factor 2), and keep
   them apart from HR's MHR and general downward-closed statements.
2. Prove the factor-2 bound for second price with personalized monopoly reserves.
3. Obtain $\mathrm{OPT} \le 4\,\mathrm{AR}$ from Units 7 and 8, and compare with HR's route.
4. Work the lower-bound family (a deterministic bidder and a capped equal-revenue bidder) exactly,
   including the atom at the cap, and explain why the limit 2 is a supremum, not attained.
5. Explain why "no reserve" or "anonymous reserve" cannot be renamed personalized pricing.

## Prerequisites

- [Unit 4](unit-04-order-statistics-and-competition-payments.md) (AR revenue), [Unit 6](unit-06-ic-virtual-surplus-and-the-optimal-auction.md) (Theorem 6.1, Theorem 6.2, virtual values), [Unit 7](unit-07-ex-ante-relaxation.md) (EAR, Problem 7.5),
  [Unit 8](unit-08-constructive-ap-bound.md) (Corollary 8.2), [Unit 2](unit-02-benchmarks-as-mechanisms.md) (Proposition 2.4, eager reserves).

## Notes

### 9.1 What HR prove (EC 2009)

- **Theorem 3.7.** In matroid environments with independent values from regular distributions,
  VCG with monopoly reserves is a 2-approximation to the optimal expected revenue. A single item is
  the rank-one uniform matroid, where VCG with monopoly reserves is the eager second-price auction
  with personalized reserves $r_i = \varphi_i^{-1}(0)$. Example 3.11 sketches a matching lower bound.
- **Theorem 4.4.** In matroid environments with independent values from regular distributions, VCG
  run on the bidders together with an independent duplicate of each (same law) earns at least half
  the optimal expected revenue of the original environment.
- **Theorem 5.1.** For a single item with independent regular values there is an anonymous reserve
  with which VCG is a 4-approximation. HR's proof (§5): by Theorem 4.4, the second-price auction with
  no reserve in the duplicated single-item environment earns at least $\mathrm{OPT}/2$; by symmetry its
  winner is an original bidder with probability $1/2$, so the original bidders pay at least
  $\mathrm{OPT}/4$; running the second-price auction on the original bidders alone with a random
  anonymous reserve distributed as the highest duplicate value reproduces that revenue, and some
  deterministic reserve in its support does at least as well.
- **Example 5.2.** One bidder has value 1, the other the equal-revenue law; every anonymous reserve
  earns at most 1 while posting $H$ to the second bidder and then 1 to the first earns $2 - 1/H$.
- **Proposition 5.3** (citing Chawla et al.): without regularity, anonymous reserves can be a
  logarithmic factor worse. HR introduce Example 5.2 as "a lower bound of two that we suspect is
  tight", and §6 asks whether the answer for anonymous reserves is "closer to 4 (Theorem 5.1) or 2
  (Example 5.2)".

Statements of HR for MHR distributions or general downward-closed environments are different
theorems and are not used here.

### 9.2 Monopoly reserves: factor 2

**Theorem 9.1.** Independent regular values with continuous positive densities on compact
intervals; $r_i = \inf\{v : \varphi_i(v) \ge 0\}$. Let $M$ be the eager second-price auction with
reserves $r$. Then $\mathrm{OPT} \le 2\,\mathrm{Rev}(M)$.

*Proof.* $M$ is DSIC, ex post IR, with zero utility at the bottom (Unit 2, Problem 2.5). By
Theorem 6.1, $\mathrm{Rev}(M) = \mathbb{E}[\varphi_{w}(v_{w})]$ where $w$ is $M$'s winner (0 if no
sale). By Theorem 6.2, $\mathrm{OPT} = \mathbb{E}[\varphi_{i^*}(v_{i^*})^+]$ with $i^*$ a bidder of
largest virtual value. On the event that $\varphi_{i^*}(v_{i^*}) \ge 0$: $v_{i^*} \ge r_{i^*}$, so
$i^*$ is eligible and $M$ sells. Split:

- if $w = i^*$, the contribution is $\varphi_w(v_w)$;
- if $w \ne i^*$, both are eligible and $w$ has the highest value among eligible bidders, so $w$
  pays at least $v_{i^*} \ge \varphi_{i^*}(v_{i^*})$ (since $(1 - G)/g \ge 0$).

Hence $\varphi_{i^*}^+ \le \varphi_w(v_w)\mathbf{1}[w = i^*] + \mathrm{pay}_w$ pointwise, where on
$\{w = i^*\}$ the first term is $\ge 0$ and on the complement we use the payment. Also
$\varphi_w(v_w) \ge 0$ whenever $w$ is eligible, so $\varphi_w(v_w)\mathbf{1}[w = i^*] \le \varphi_w(v_w)$.
Taking expectations, $\mathrm{OPT} \le \mathbb{E}[\varphi_w(v_w)] + \mathbb{E}[\mathrm{pay}_w] = 2\,\mathrm{Rev}(M)$. $\square$

### 9.3 Anonymous reserve: factor 4

Corollary 8.2 gives $\mathrm{OPT} \le 4\,\mathrm{AP}$, and Proposition 2.4 gives
$\mathrm{AP} \le \mathrm{AR}$. So $\mathrm{OPT} \le 4\,\mathrm{AR}$, the constant of HR's Theorem 5.1,
by the anonymous-pricing route of A rather than HR's duplicate-bidder route.

### 9.4 The lower-bound family

Bidder A: value 1. Bidder B, cap $H > 1$: $\Pr(B \ge x) = 1/x$ for $1 \le x \le H$, so B has an atom
of mass $1/H$ at $H$. Both laws are regular (Unit 7, Problem 7.5 computes their curves).

- $\mathrm{SPM}$ (offer $H$ to B, then 1 to A) $= 2 - 1/H$.
- $\mathrm{OPT} = 2 - 1/H$, since $\mathrm{EAR} = 2 - 1/H$ (Problem 7.5).
- $\mathrm{AP} = 1$: for $p \le 1$ the item sells surely at $p$; for $1 < p \le H$ only B buys,
  with probability $1/p$ (at $p = H$ by the atom); for $p > H$ nobody does.
- $\mathrm{AR} = 1$: for $r \le 1$ both are eligible and the second-highest value is exactly 1 (A's
  value; B $\ge 1$); for $1 < r \le H$ only B can be eligible and pays $r$, with probability $1/r$.

So $\mathrm{OPT}/\mathrm{AR} = 2 - 1/H < 2$ for every $H$, with supremum 2 as $H \to \infty$. HR's
Example 5.2 uses the uncapped law, whose $\mathrm{OPT}$ is a supremum approached by the capped
mechanisms.

**Discrimination is the source of the gap.** On this instance the second-price auction with no
reserve earns 1 (second-highest value 1 always), the same as AR and AP. The eager auction with
personalized reserves $(r_A, r_B) = (1, H)$ earns $H\cdot\tfrac1H + 1\cdot(1 - \tfrac1H) = 2 - 1/H$:
the extra revenue comes from treating B differently, which an anonymous reserve cannot do.

**Monopoly reserves are not unique.** B's virtual value is $0$ on $[1, H)$ and the atom has
virtual value $H$; every $r_B \in [1, H]$ is a monopoly price (revenue 1). With $r_B = 1$ the
personalized-reserve auction earns 1, with $r_B = H$ it earns $2 - 1/H$; both satisfy
Theorem 9.1's factor 2, but only one is near-optimal. Theorem 9.1 above is proved for compact
densities with $r_i = \inf\{\varphi_i \ge 0\}$. This instance has an atom and lies outside Theorem 9.1
as stated; the course proves no atom version of it, and the revenues above are computed directly.

## Problems

**9.1 (short).** For $H = 4$ compute SPM, OPT, AP and AR exactly.

**9.2 (short).** For $H = 4$ evaluate $\mathrm{AR}(4)$ with the ties-buy rule and with a rule that
sells only when a value strictly exceeds the reserve.

**9.3 (proof).** Prove Theorem 9.1.

**9.4 (proof).** Prove $\mathrm{AR} = 1$ for every $H$ in §9.4, computing $\mathrm{AR}(r)$ from
Proposition 4.1.

**9.5 (higher level).** Show that $\sup_H \mathrm{OPT}/\mathrm{AR} = 2$ over this family is not
attained, and explain why this does not show the worst case of $\mathrm{OPT}/\mathrm{AR}$ is 2
(Unit 11, Theorem 11.3).

## Worked solutions

**9.1.** $\mathrm{SPM} = 4\cdot\tfrac14 + 1\cdot\tfrac34 = \tfrac74$; $\mathrm{OPT} = \mathrm{EAR} = \tfrac74$;
$\mathrm{AP} = \mathrm{AR} = 1$. Ratio $7/4$.

**9.2.** Ties buy: B $= 4$ with probability $1/4$, revenue $4\cdot\tfrac14 = 1$. Strict rule: no
value exceeds 4, revenue 0.

**9.3.** In §9.2.

**9.4.** For $r \le 1$: $r\cdot 1 + \int_r^\infty \Pr(Y_{(2)} > t)\,dt = r + (1 - r) = 1$, since
$Y_{(2)} = 1$ surely. For $1 < r \le H$: $Y_{(2)} \le 1 < r$, so $\mathrm{AR}(r) = r\Pr(B \ge r) = 1$.
For $r > H$: 0.

**9.5.** $2 - 1/H < 2$ for each finite $H$ and $\to 2$. Thm 3 of J (Unit 11) exhibits instances
with ratio above 2.13, so the supremum of the family is not the worst case.

## Lean cross-references (ATLAS at `94ece870`)

- The planned roadmap page "Bulow–Klemperer theorem" (`GameTheory/mechanism-design/single-parameter-auctions/`)
  and the optimal-auction node of Unit 6 are the graph nodes nearest to HR's theorems.
- `MD.monotone_allocation_of_monotone_virtualValue` supports the monotonicity used in Theorem 9.1.
- `S.integral_sum_payment_eq` is Theorem 6.1, used in Theorem 9.1 for the eager auction's revenue.

### Companion proofs

[Public proof snapshot](README.md#companion-link-status), 2026-12-06 (UTC):

- [PersonalizedReserveApprox](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserveApprox.lean) ([PR #19188](https://github.com/facebookresearch/atlas-lean/pull/19188), merged 2026-12-05 as `d50fc27a`): `MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_revenue_le_two_mul_monopolyReserve`. This covers the factor-two personalized-reserve result for independent regular positive continuous densities on compact nonnegative intervals.
- [PersonalizedReserveRegular](https://github.com/facebookresearch/atlas-lean/blob/862b178e9b0633e39ae1a324034e3bc94a5f35de/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserveRegular.lean) ([PR #19498](https://github.com/facebookresearch/atlas-lean/pull/19498), merged 2026-12-06 as `d2440e61`): `MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular_of_slices`. For independent nonnegative raw-regular laws this gives the factor-four bound with the real common-reserve benchmark. It assumes measurable feasible allocations, jointly integrable payments, integrable payment slices at every nonnegative report, truthfulness on every interval $[0,b]$, and nonnegative truthful utility at zero. It does not assert that an optimal reserve is attained.
