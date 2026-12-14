# Sobolev–Gagliardo–Nirenberg embedding on bounded C¹ domains

On a bounded $C^1$ domain $U \subseteq \mathbb{R}^n$ in the subcritical regime $1 \le p < n$, the Sobolev space $W^{1,p}(U)$ embeds continuously into $L^{p^*}(U)$ for the Sobolev conjugate exponent $p^* = np / (n - p)$.

Let $U \subseteq \mathbb{R}^n$ ($n \ge 2$) be a bounded open set with $C^1$ boundary, let $1 \le p < n$, and set

$$
p^* = \frac{np}{n - p}.
$$

Then $W^{1,p}(U) \subseteq L^{p^*}(U)$ and there exists a constant $C = C(n, p, U) > 0$ such that for every $u \in W^{1,p}(U)$,

$$
\|u\|_{L^{p^*}(U)} \le C \|u\|_{W^{1,p}(U)}.
$$

Consequently, by Hölder's inequality on bounded $U$, $W^{1,p}(U)$ embeds continuously into $L^q(U)$ for every $1 \le q \le p^*$. The proof extends $u$ to $Eu \in W^{1,p}(\mathbb{R}^n)$ with compact support via the Sobolev extension theorem and applies the whole-space Gagliardo–Nirenberg–Sobolev inequality ($j = 0, m = 1, \theta = 1$).

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Sobolev extension theorem on bounded C¹ domains](sobolev-extension-theorem.md)
- [Global approximation by functions smooth up to the boundary on C¹ domains](global-smooth-approximation-up-to-boundary.md)
- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](gagliardo-nirenberg-sobolev-inequality-rn.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 5.6.1, Theorem 2 (Estimates for $W^{1,p}(U)$), p. 278.
- [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 9.3, Corollary 9.14, p. 284.
