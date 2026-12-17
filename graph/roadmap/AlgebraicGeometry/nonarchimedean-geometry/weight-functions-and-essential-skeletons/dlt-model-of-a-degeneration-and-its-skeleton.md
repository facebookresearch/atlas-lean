# Dlt-model of a degeneration and its skeleton

Let $k$ be a field of characteristic $0$, let $C$ be a connected smooth algebraic curve over $k$, let $s$ be a $k$-rational point of $C$ and $C^\circ=C\setminus\{s\}$. A uniformizer $t$ at $s$ identifies $\widehat{\mathcal O}_{C,s}$ with $R=k[[t]]$; let $K=k((t))$. Let $X$ be a smooth proper $C^\circ$-scheme with geometrically connected fibers, and write $X_K$ for its base change to $K$.

A **model** of $X$ over $C$ is a flat separated $C$-scheme of finite type $\mathcal X$ with an isomorphism $\mathcal X\times_CC^\circ\cong X$; its fiber over $s$ is $\mathcal X_s$. Let $\mathcal X^{\mathrm{snc}}\subseteq\mathcal X$ be the open subscheme of points where $\mathcal X$ is regular and $\mathcal X_s$ is a divisor with strict normal crossings.

For normal models $\mathcal Y,\mathcal X$ of $X$ and a proper morphism of models $h\colon\mathcal Y\to\mathcal X$ with $K_{\mathcal X}+(\mathcal X_s)_{\mathrm{red}}$ $\mathbb Q$-Cartier, the **log pullback** of $(\mathcal X_s)_{\mathrm{red}}$ to $\mathcal Y$ is the unique $\mathbb Q$-Weil divisor $\Delta$ on $\mathcal Y$ with $K_{\mathcal Y}+\Delta$ $\mathbb Q$-linearly equivalent to $h^*(K_{\mathcal X}+(\mathcal X_s)_{\mathrm{red}})$ and $h_*\Delta=(\mathcal X_s)_{\mathrm{red}}$. A log resolution of $(\mathcal X,\mathcal X_s)$ is a proper morphism of models $h\colon\mathcal Y\to\mathcal X$ with $\mathcal Y=\mathcal Y^{\mathrm{snc}}$. A **dlt-model** of $X$ is a normal model $\mathcal X$, proper over $C$, such that $K_{\mathcal X}+(\mathcal X_s)_{\mathrm{red}}$ is $\mathbb Q$-Cartier and, for every log resolution $h\colon\mathcal Y\to\mathcal X$ of $(\mathcal X,\mathcal X_s)$ and every irreducible component $E$ of $\mathcal Y_s$, the multiplicity of $E$ in the log pullback of $(\mathcal X_s)_{\mathrm{red}}$ is at most $1$, and $h(E)$ meets $\mathcal X^{\mathrm{snc}}$ when it equals $1$; the source gives this as equivalent to the pair $(\mathcal X,(\mathcal X_s)_{\mathrm{red}})$ being divisorially log terminal in the sense of Kollár. Semi-ampleness below is relative to the structure morphism $\mathcal X\to C$. A dlt-model is a **good minimal dlt-model** if $\mathcal X$ is $\mathbb Q$-factorial and $K_{\mathcal X}+(\mathcal X_s)_{\mathrm{red}}$ is semi-ample over $C$, where $K_{\mathcal X}$ is a relative canonical divisor of $\mathcal X$ over $C$.

Let $\mathcal X^{\mathrm{snc}}_R$ be the base change of $\mathcal X^{\mathrm{snc}}$ to $\operatorname{Spec}R$. Following the source, the **skeleton** of $\mathcal X$ is $\operatorname{Sk}(\mathcal X)=\operatorname{Sk}(\mathcal X^{\mathrm{snc}}_R)\subseteq X_K^{\mathrm{an}}$. The **dual complex** of the pair $(\mathcal X,(\mathcal X_s)_{\mathrm{red}})$ has one cell for each irreducible component of an intersection of irreducible components of $\mathcal X_s$; the source glues these cells as in de Fernex, Kollár and Xu, Definition 8, and for $k$ not algebraically closed takes the quotient of the Galois-equivariant complex.

## Depends on

- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)

## Proof depends on

None.

## Sources

- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, [arXiv:1307.4041v2](https://arxiv.org/abs/1307.4041v2) (2016), read; published as American Journal of Mathematics 138 (2016), no. 6, 1645–1667, (2.2.1)–(2.2.3), p. 4, (2.3.1)–(2.3.3), p. 5, and (3.1.2), p. 7; the source takes these notions from Kollár, 2013, *Singularities of the minimal model program*, 4.15 (Terminology and conventions, p. 3; not read; unverified).
