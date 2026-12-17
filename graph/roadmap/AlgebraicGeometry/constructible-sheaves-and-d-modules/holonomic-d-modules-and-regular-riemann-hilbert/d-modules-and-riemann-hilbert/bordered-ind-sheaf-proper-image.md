# Proper direct image of bordered ind-sheaves

Fix a field $\mathbf{k}$. Let $(M,\widehat M)$ and $(N,\widehat N)$ be bordered spaces: $M$ and $N$ are open in their respective ambient spaces, and all four spaces are Hausdorff, locally compact, countable unions of compact subsets, and of finite flabby dimension (flabby resolutions of sheaves of $\mathbf{k}$-vector spaces have a uniform bound on their required length). Let $f:M\to N$ be continuous. It defines a bordered-space morphism when the closure of its graph $\Gamma_f$ in $\widehat M\times\widehat N$ projects properly to $\widehat M$, meaning that inverse images of compact sets are compact.

Write $D^b(I\mathbf{k}_Z)$ for the bounded derived category of ind-sheaves of $\mathbf{k}$-vector spaces on $Z$. For $Z=M,N$, work in the bordered category $D^b(I\mathbf{k}_{(Z,\widehat Z)})$, the Verdier quotient of $D^b(I\mathbf{k}_{\widehat Z})$ by the essential image of direct image from the closed complement $\widehat Z\setminus Z$. In other words, the quotient inverts maps whose cones lie in that image. Ordinary sheaves are viewed as ind-sheaves via the filtered diagram of their restrictions to relatively compact open subsets extended by zero.

Let $G\in D^b(I\mathbf{k}_{(M,\widehat M)})$ have ambient representative $\widehat G$, and let $p_M,p_N$ be the projections of $\widehat M\times\widehat N$. The bordered proper direct image $Rf_{!!}G$ is the class in $D^b(I\mathbf{k}_{(N,\widehat N)})$ of

$$
Rp_{N!!}\bigl(\mathbf{k}_{\Gamma_f}\otimes^L_{\mathbf{k}}p_M^{-1}\widehat G\bigr).
$$

Here $\mathbf{k}_{\Gamma_f}$ is the constant sheaf on the graph in the interiors, extended by zero to the ambient product; the graph closure is used only in the properness condition. On the ambient spaces, $Rp_{N!!}$ is the right derived functor of the ind-sheaf operation that applies sheaf proper direct image to each term of a filtered presentation by compactly supported sheaves.

## Depends on

- [Ind Sheaf](../../ind-sheaves-and-their-operations/compact-support-ind-sheaves/ind-sheaf.md)
- [Tensor Source](../../ind-sheaves-and-their-operations/bounded-ind-operation-sources/tensor-source.md)

## Proof depends on

None.

## Sources

- Andrea D'Agnolo and Masaki Kashiwara, "Riemann–Hilbert correspondence for holonomic D-modules", Publications Mathématiques de l'IHÉS 123 (2016), 69–197, doi:10.1007/s10240-015-0076-y; arXiv:1311.2374v2, §2.2, Definitions 3.2.1, 3.2.6, and 3.3.4, and the graph formula in the proof of Lemma 3.3.10.
