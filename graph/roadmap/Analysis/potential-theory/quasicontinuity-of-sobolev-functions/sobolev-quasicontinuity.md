# Sobolev quasicontinuity

Fix $1<p<\infty$. A function $u:\mathbb R^n\to[-\infty,+\infty]$ is **$p$-quasicontinuous** if for every $\varepsilon>0$ there is an open set $G\subseteq\mathbb R^n$ with $\operatorname{cap}_p(G)<\varepsilon$ such that $u$ is finite on $\mathbb R^n\setminus G$ and its restriction there is continuous as a real-valued function in the subspace topology.

Use the inhomogeneous Sobolev capacity: $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The gradient has Euclidean length and an empty infimum is $+\infty$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.3](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110), Department of Mathematics, Aalto University, 2026, Definition 4.23 and Remark 4.24, printed p. 107; the open-exceptional-set convention uses outer regularity, §4.1, Remark 4.5, p. 95. The capacity convention is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
