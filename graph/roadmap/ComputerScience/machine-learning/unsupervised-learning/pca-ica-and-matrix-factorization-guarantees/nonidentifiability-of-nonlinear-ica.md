# Non-identifiability of nonlinear ICA

Every random vector with a density positive on an open convex set can be mapped to one with independent uniform components, and in dimension at least two there are infinitely many essentially different such maps, so nonlinear ICA is not identifiable.

**Theorem (Hyvärinen–Pajunen).** Let $x=(x_1,\dots,x_n)$ be a random vector in $\mathbb R^n$ with a density $p$ that is positive on an open convex set $U$ and zero outside, and write $Q=(0,1)^n$. For $k\le n$ let $p_{1:k}(y)=\int p(y,z)\,dz\in(0,\infty]$ be the marginal of the first $k$ coordinates computed from $p$, and let $U_0\subseteq U$ be the set of $x\in U$ at which $p_{1:k-1}(x_{1:k-1})<\infty$ and $p_{1:k}(x_{1:k-1},\cdot)$ is integrable for every $k\le n$. Then $U_0$ is a Borel set with $\mathbb P(x\in U_0)=1$, and on $U_0$ the conditional distribution functions

$$
F_k(t\mid x_{1:k-1})=\frac{1}{p_{1:k-1}(x_{1:k-1})}\int_{-\infty}^tp_{1:k}(x_{1:k-1},s)\,ds\qquad(k\ge2),\qquad F_1(t)=\int_{-\infty}^tp_1(s)\,ds,
$$

have positive finite normalizers.

1. (existence) The conditional-quantile map $g$, $g_1(x)=F_1(x_1)$ and $g_k(x)=F_k(x_k\mid x_{1:k-1})$ for $k\ge2$, is a Borel map from $U_0$ into $Q$, injective on $U_0$, and $y=g(x)$ has independent components, each uniform on $(0,1)$. If moreover $U$ is bounded and $p$ extends to a continuous function on the closure of $U$, then $U_0=U$ and $g$ is a homeomorphism from $U$ onto $Q$.
2. (non-uniqueness, $n\ge2$) Let $\Phi:Q\to\mathbb R^n$ apply the standard normal quantile function in each coordinate. For every orthogonal $n\times n$ matrix $R$, the map $g_R=\Phi^{-1}\circ R\circ\Phi\circ g$ again yields independent uniform components; for $R$ not a signed permutation, $g_R$ is not of the form $\pi\circ(h_1\times\cdots\times h_n)\circ g$ with a permutation $\pi$ and coordinatewise bijections $h_i$. Hence there are infinitely many essentially different solutions.

For $n=1$ the solution is unique among strictly monotone (equivalently, continuous bijective) maps up to orientation, so the non-uniqueness statement requires $n\ge2$. Outside $U_0$ the normalizers can be infinite even for a positive density (for example after modifying $p$ on a null line), which is why the general statement is made on $U_0$.

## Expansion

By Tonelli, the prefix marginals are measurable with values in $(0,\infty]$ and finite almost everywhere, so $U_0$ is Borel of full probability. On $U_0$, each slice $\{s:(x_{1:k-1},s)\in U\}$ is a nonempty open interval on which $p_{1:k}(x_{1:k-1},s)>0$ (an integral of the positive $p$ over a nonempty open set), so $F_k(\cdot\mid x_{1:k-1})$ is strictly increasing there; injectivity follows coordinate by coordinate. The chain rule for conditional laws shows each $g_k(x)$ is uniform on $(0,1)$ and independent of $g_1,\dots,g_{k-1}$. Under boundedness and continuity on the closure, all prefix marginals are finite, positive and continuous by dominated convergence, so $g$ is continuous with continuous inverse. Non-uniqueness: $\Phi\circ g(x)$ is a standard Gaussian vector, invariant under orthogonal $R$.

## Depends on

- [Comon's identifiability theorem for linear ICA](../../../../InformationTheory/signal-processing/blind-source-separation-and-ica/comon-ica-identifiability-theorem.md)

## Proof depends on

- [Comon's identifiability theorem for linear ICA](../../../../InformationTheory/signal-processing/blind-source-separation-and-ica/comon-ica-identifiability-theorem.md)

## Sources

- A. Hyvärinen and P. Pajunen, *Nonlinear independent component analysis: existence and uniqueness results*, Neural Networks 12(3) (1999), existence and non-uniqueness theorems. <https://doi.org/10.1016/S0893-6080(98)00140-3>
