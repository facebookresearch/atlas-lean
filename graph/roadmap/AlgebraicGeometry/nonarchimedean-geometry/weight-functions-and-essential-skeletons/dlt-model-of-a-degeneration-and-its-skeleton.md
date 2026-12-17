# Dlt-model of a degeneration and its skeleton

Let $k$ be a field of characteristic $0$, let $C$ be a connected smooth algebraic curve over $k$, let $s$ be a $k$-rational point of $C$ and $C^\circ=C\setminus\{s\}$. A uniformizer $t$ at $s$ identifies $\widehat{\mathcal O}_{C,s}$ with $R=k[[t]]$; let $K=k((t))$. Let $X$ be a smooth proper $C^\circ$-scheme with geometrically connected fibers, and write $X_K$ for its base change to $K$.

A **model** of $X$ over $C$ is a flat separated $C$-scheme of finite type $\mathcal X$ with an isomorphism $\mathcal X\times_CC^\circ\cong X$; its fiber over $s$ is $\mathcal X_s$. Let $\mathcal X^{\mathrm{snc}}\subseteq\mathcal X$ be the open subscheme of points where $\mathcal X$ is regular and $\mathcal X_s$ is a divisor with strict normal crossings.

A **dlt-model** of $X$ is a normal model $\mathcal X$, proper over $C$, such that the pair $(\mathcal X,(\mathcal X_s)_{\mathrm{red}})$ is divisorially log terminal: it is log canonical, and each of its log canonical centers meets $\mathcal X^{\mathrm{snc}}$. Log canonical and dlt pairs and their log canonical centers are taken in the sense of Kollár, which the source follows: the boundary $(\mathcal X_s)_{\mathrm{red}}$ has all coefficients $1$, $K_{\mathcal X}+(\mathcal X_s)_{\mathrm{red}}$ is $\mathbb Q$-Cartier, and semi-ampleness is relative to the structure morphism $\mathcal X\to C$. A dlt-model is a **good minimal dlt-model** if $\mathcal X$ is $\mathbb Q$-factorial and $K_{\mathcal X}+(\mathcal X_s)_{\mathrm{red}}$ is semi-ample over $C$, where $K_{\mathcal X}$ is a relative canonical divisor of $\mathcal X$ over $C$.

Let $\mathcal X^{\mathrm{snc}}_R$ be the base change of $\mathcal X^{\mathrm{snc}}$ to $\operatorname{Spec}R$. The **skeleton** of $\mathcal X$ is $\operatorname{Sk}(\mathcal X)=\operatorname{Sk}(\mathcal X^{\mathrm{snc}}_R)\subseteq X_K^{\mathrm{an}}$. The **dual complex** of the pair $(\mathcal X,(\mathcal X_s)_{\mathrm{red}})$ is the cell complex with one $(c-1)$-cell for each irreducible component of an intersection of $c$ distinct irreducible components of $\mathcal X_s$, glued along the inclusions of these strata.

## Depends on

- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)

## Proof depends on

None.

## Expansion

- Prove that $\mathcal X^{\mathrm{snc}}_R$ is an [sncd-model](sncd-model-and-its-berkovich-skeleton.md) of $X_K$ (not covered in Nicaise and Xu, 2016, arXiv:1307.4041v2, (3.1.2), p. 7).

## Sources

- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, [arXiv:1307.4041v2](https://arxiv.org/abs/1307.4041v2) (2016), read; published as American Journal of Mathematics 138 (2016), no. 6, 1645–1667, (2.2.1)–(2.2.3), p. 4, (2.3.1)–(2.3.3), p. 5, and (3.1.2), p. 7; the source takes these notions from Kollár, 2013, *Singularities of the minimal model program*, 4.15 (Terminology and conventions, p. 3; not read; unverified).
