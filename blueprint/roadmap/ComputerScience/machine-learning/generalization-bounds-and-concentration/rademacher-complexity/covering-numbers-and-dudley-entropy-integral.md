# Covering numbers and Dudley entropy integral

This node collects covering-number bounds on empirical Rademacher complexity.

## Expansion

A sound expansion has separate pages for:

1. **Conventions.** For a class $F$ of real functions and a sample $S = (z_1, \dots, z_m)$, the empirical
   metric is $d_S(f, g) = (\frac1m \sum_i (f(z_i) - g(z_i))^2)^{1/2}$, $N(F, \varepsilon)$ is the least size of a
   proper $\varepsilon$-cover in $d_S$, that is, of a subset of $F$, and the empirical Rademacher complexity is
   $\mathbb{E}_\sigma \sup_{f \in F} \frac1m \sum_i \sigma_i f(z_i)$.
2. **Single-scale bound.** For every $\varepsilon > 0$, the Rademacher complexity is at most
   $\varepsilon + D\sqrt{2 \log N(F, \varepsilon)/m}$ with $D$ the $d_S$-diameter of $F$ (natural logarithm).
3. **Dudley's chaining bound.** If every $f \in F$ takes values in $[-1, 1]$ on the sample and $F$ contains the zero
   function, the Rademacher complexity is at most
   $\inf_{0 < \alpha \le 1/2} \bigl(4\alpha + \frac{12}{\sqrt m} \int_\alpha^{1/2} \sqrt{\ln N(F, \varepsilon)}\, d\varepsilon\bigr)$.
   The page restricts $\alpha$ to $0 < \alpha \le 1/2$, the range Telgarsky's proof covers.

## Depends on

- [Rademacher complexity](rademacher-complexity.md)

## Proof depends on

- [Massart's finite-class lemma](rademacher-complexity-le-of-finite.md)

## Remarks

**The source's version.** Telgarsky's Theorem 15.2 (Dudley) reads: "Let $U\subseteq [-1,+1]^n$ be given with $0\in U$. $\textrm{URad}(U) \leq \inf_{N \in \mathbb{Z}_{\geq 1}} \left( n \cdot 2^{-N+1} + 6\sqrt{n} \sum_{i=1}^{N-1} 2^{-i} \sqrt{\ln \mathcal{N}(U, 2^{-i}\sqrt{n}, \|\cdot\|_2[)]} \right) \leq \inf_{\alpha > 0} \left( 4\alpha \sqrt{n} + 12\int_{\alpha}^{\sqrt{n}/2} \sqrt{\ln \mathcal{N}(U, \beta , \|\cdot\|_2[)]} \mathrm{d}\beta \right)$." Square brackets supply a closing parenthesis that the source omits. Its Definition 15.1 reads: "Given a set $U$, scale $\epsilon$, norm $\|\cdot\|$, $V\subseteq U$ is a **(proper) cover** when $\sup_{a\in U} \inf_{b\in V} \|a-b\| \leq \epsilon$. Let $\mathcal{N}(U,\epsilon,\|\cdot\|)$ denote the **covering number**: the minimum cardinality (proper) cover."

## Sources

- M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d (alpha), Definition 15.1, Theorem 15.1 (single scale) and Theorem 15.2 (Dudley), stated for the unnormalized Rademacher complexity of $U \subseteq [-1,1]^n$ with $0 \in U$ and unnormalized Euclidean covers; dividing by $n = m$ and rescaling the radius by $\sqrt m$ gives items 2 and 3. <https://mjt.cs.illinois.edu/dlt/>
