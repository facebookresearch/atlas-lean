# Gabor reconstruction on the dual of Feichtinger's algebra

Let $d\ge1$ and $\Lambda=\alpha\mathbb Z^d\times\beta\mathbb Z^d$ with $\alpha,\beta>0$. Let $C_g$ and $D_\gamma$ be the [Gabor analysis and synthesis operators](gabor-analysis-and-synthesis-on-modulation-spaces.md) for windows $g,\gamma\in S_0(\mathbb R^d)$, and let $\langle f,h\rangle$ for $f\in S_0'(\mathbb R^d)$ and $h\in S_0(\mathbb R^d)$ be the pairing that extends the inner product of $L^2(\mathbb R^d)$.

Suppose that $g$ and $\gamma$ are dual windows: the [mixed frame operator](gabor-system-and-frame-operator.md) $S_{g,\gamma,\Lambda}$ is the identity of $L^2(\mathbb R^d)$. Then

$$
D_\gamma C_gf=f\qquad\text{and}\qquad D_gC_\gamma f=f\qquad\text{for every }f\in S_0'(\mathbb R^d),
$$

that is,

$$
f=\sum_{k,n\in\mathbb Z^d}\langle f,M_{\beta n}T_{\alpha k}g\rangle\,M_{\beta n}T_{\alpha k}\gamma=\sum_{k,n\in\mathbb Z^d}\langle f,M_{\beta n}T_{\alpha k}\gamma\rangle\,M_{\beta n}T_{\alpha k}g,
$$

and both series converge unconditionally in the weak-$*$ topology of $S_0'(\mathbb R^d)$. For $f\in S_0(\mathbb R^d)$ they converge unconditionally in the norm of $S_0(\mathbb R^d)$.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Gabor analysis and synthesis operators on modulation spaces](gabor-analysis-and-synthesis-on-modulation-spaces.md)
- [Feichtinger algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra.md)
- [Duality of modulation spaces and the Wiener amalgam bridge](../modulation-spaces-and-uncertainty/modulation-space-duality-and-wiener-amalgam-bridge.md)

## Proof depends on

- [Gabor analysis and synthesis operators on modulation spaces](gabor-analysis-and-synthesis-on-modulation-spaces.md), for $p=q=1$, $p=q=2$ and $p=q=\infty$
- [Duality of modulation spaces and the Wiener amalgam bridge](../modulation-spaces-and-uncertainty/modulation-space-duality-and-wiener-amalgam-bridge.md), for $S_0'(\mathbb R^d)$ as the dual space and the inclusions $S_0(\mathbb R^d)\subset L^2(\mathbb R^d)\subset S_0'(\mathbb R^d)$
- [Window independence and Banach structure of modulation spaces](../modulation-spaces-and-uncertainty/modulation-space-window-independence-and-banach-structure.md), for $M^{2,2}(\mathbb R^d)=L^2(\mathbb R^d)$

## Expansion

Compare the statement with the reconstruction formulas in the cited chapter.

## Sources

- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, doi:10.1007/978-1-4612-0003-1, Chapter 12, §12.2: background, for Gabor expansions of distributions in modulation spaces.
- The statement in this form and its proof are derived here.
