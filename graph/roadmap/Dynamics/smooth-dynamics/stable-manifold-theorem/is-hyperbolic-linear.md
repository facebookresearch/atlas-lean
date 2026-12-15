# Hyperbolic linear map

A continuous linear map $L$ from $\mathbb{R}^n$ to itself is
hyperbolic when none of its complex eigenvalues lies on the unit circle, that is, every complex
root $\mu$ of the characteristic polynomial of $L$ satisfies $|\mu| \ne 1$.

## Which vectors have a bounded past?

A vector with a rapidly growing forward orbit need not lie in the unstable subspace. For $T(s,u)=(0,2u)$ on $\mathbb R^2$ with the maximum norm, $x=(1,1)$ satisfies $\|T^nx\|=2^n\|x\|$ for every $n\ge 0$. But $x$ is not on the unstable axis: it does not even have a preimage. Replacing the zero block by multiplication by $1/2$ makes $T$ invertible without fixing the forward test. The past of $(1,1)$ then exists but is unbounded.

Here is the orbit test without assuming an inverse on the whole space. Suppose a bounded linear operator $T$ on a real Banach space has an algebraic direct sum $E=S\oplus U$ of invariant subspaces. Assume that $T_U=T|_U$ is bijective and that, for some $C\ge 1$, $0<a<1<b$ and every $n\ge0$,

$$\|T^n s\|\le C a^n\|s\|\quad(s\in S),\qquad \|T_U^{-n}u\|\le C b^{-n}\|u\|\quad(u\in U).$$

These estimates themselves give continuous projections. Indeed choose $N$ with $b^N/C>Ca^N$. Writing $x=s+u$, bound $\|T^Nu\|$ below by $b^N\|u\|/C$ and above by $\|T^N\|\,\|x\|+Ca^N(\|x\|+\|u\|)$. Rearranging gives $\|u\|\le(\|T^N\|+Ca^N)\|x\|/(b^N/C-Ca^N)$, so the unstable projection $x\mapsto u$ is bounded. The stable projection $P:x\mapsto s$ is also bounded. Both subspaces are closed, since each is the kernel of the other projection.

The stable space consists exactly of the points with bounded forward orbit: a nonzero unstable component grows exponentially, whereas the stable component decays. The unstable space consists exactly of the endpoints of **bounded backward histories**. Such a history is a sequence $(x_{-n})_{n\ge0}$ with $x_0=x$, $Tx_{-n-1}=x_{-n}$ and $M=\sup_n\|x_{-n}\|<\infty$. Since $P$ commutes with $T$, we have $\|Px\|=\|T^n P x_{-n}\|\le Ca^n\|P\|M$ for all $n$. Thus $x\in U$. The same argument applies at each earlier time, so the only bounded history is $x_{-n}=T_U^{-n}x$. Conversely this formula gives an exponentially decaying history for every $x\in U$. Both spaces are therefore determined by $T$, even when $T$ is singular.

## Sources for the bounded-history test

- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*, M2, 2022–23, §5.1, Lemma 5.1, pp. 101–103](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf#page=102), for the splitting estimates and uniqueness question. The forward lower bound following (40) does not characterize the unstable space.
- F. Battelli, M. Franca and K. J. Palmer, [*Exponential dichotomy for noninvertible linear difference equations*](https://doi.org/10.1080/10236198.2021.2005036), §2 and Lemma 3.1 ([accepted manuscript](https://hdl.handle.net/11585/846178)). For finite-dimensional, possibly time-dependent systems with a dichotomy, the lemma identifies the stable values by bounded futures and the unstable values by the existence of a unique bounded past. The projection estimate above treats the constant-operator Banach-space setting directly.
