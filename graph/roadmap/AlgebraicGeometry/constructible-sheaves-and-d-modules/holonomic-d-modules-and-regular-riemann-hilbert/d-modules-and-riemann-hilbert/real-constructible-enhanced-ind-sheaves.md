# Real-constructibility of enhanced ind-sheaves

Let $X$ be a complex manifold with its underlying real analytic structure, let $P=\mathbb P^1(\mathbb R)$, and put $N_\infty=(X\times\mathbb R,X\times P)$. Write $\pi:N_\infty\to X$ for the projection and $Q:D^b(I\mathbb C_{N_\infty})\to E^b(I\mathbb C_X)$ for the Verdier quotient by the full subcategory of objects isomorphic to $\pi^{-1}L$ with $L\in D^b(I\mathbb C_X)$. If $S$ is locally closed, $\mathbb C_S$ denotes its constant sheaf extended by zero. For an ambient complex $G$, write $G_{N_\infty}$ for its class in the bordered category, using the ordinary-sheaf embedding when needed.

An object $K\in E^b(I\mathbb C_X)$ is **real-constructible** if for every subanalytic open $U\subset X$ with compact closure there exists a bounded complex $F$ of ordinary sheaves of $\mathbb C$-vector spaces on $X\times P$ whose cohomology sheaves restrict to locally constant sheaves of finite rank on the strata of a locally finite subanalytic stratification, such that

$$
\pi^{-1}\mathbb C_U\otimes_{\mathbb C}^L K\simeq
Q\left(\left(\varinjlim_{a\to+\infty}^{\mathrm{ind}}\mathbb C_{\{(x,t)\in X\times\mathbb R:t\ge a\}}\right)_{N_\infty}\stackrel{+}{\otimes} F_{N_\infty}\right).
$$

The colimit is taken in ind-sheaves on $X\times P$, with the restriction map from the half-space at $a$ to the one at $b$ for $a\le b$ in $\mathbb R$. The tensor on the left means ordinary derived tensor by the pullback from $X$ on a bordered representative of $K$, followed by $Q$; this preserves the quotient kernel since it sends $\pi^{-1}L$ to $\pi^{-1}(\mathbb C_U\otimes_{\mathbb C}^L L)$. The full subcategory satisfying this test is $E^b_{\mathbb R\text{-c}}(I\mathbb C_X)$.

## Depends on

- [Proper direct image of bordered ind-sheaves](bordered-ind-sheaf-proper-image.md)
- [Additive convolution on bordered derived ind-sheaves](bordered-additive-convolution.md)
- [Ind Sheaf](../../ind-sheaves-and-their-operations/compact-support-ind-sheaves/ind-sheaf.md)
- [Enhanced Space](../../bordered-spaces-and-enhanced-ind-sheaves/enhanced-ind-quotient-models/enhanced-space.md)
- [Enhanced Quotient](../../bordered-spaces-and-enhanced-ind-sheaves/enhanced-ind-quotient-models/enhanced-quotient.md)
- [Tensor Source](../../ind-sheaves-and-their-operations/bounded-ind-operation-sources/tensor-source.md)
- [Is Subanalytic At](../../subanalytic-sheaves-and-tempered-distributions/subanalytic-coordinate-models/is-subanalytic-at.md): the local test for the strata, applied in real analytic charts of $X\times P$, which has odd real dimension $2\dim_{\mathbb C}X+1$.
- [Locally Finite Rank](../../subanalytic-sheaves-and-tempered-distributions/subanalytic-constructible-sheaves/locally-finite-rank.md): the condition on each cohomology sheaf along each stratum.

## Proof depends on

None.

## Sources

- Andrea D'Agnolo and Masaki Kashiwara, "Riemann–Hilbert correspondence for holonomic D-modules", Publications Mathématiques de l'IHÉS 123 (2016), 69–197, doi:10.1007/s10240-015-0076-y; arXiv:1311.2374v2, §§1.10–1.11, pp. 4–5.
