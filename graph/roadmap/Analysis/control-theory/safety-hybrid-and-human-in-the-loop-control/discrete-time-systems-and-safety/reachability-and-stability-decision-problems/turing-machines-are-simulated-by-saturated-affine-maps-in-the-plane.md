# Turing machines are simulated by saturated affine maps in the plane

Let $\sigma:\mathbb R\to\mathbb R$ be the saturation $\sigma(x)=x$ for $|x|\le1$, $\sigma(x)=1$ for $x\ge1$ and $\sigma(x)=-1$ for $x\le-1$, applied to each coordinate of a vector. A *$\sigma$-function* is a map $f:\mathbb R^n\to\mathbb R^{n'}$ of the form $f(x)=\sigma(Ax+b)$ with $A\in\mathbb Q^{n'\times n}$ and $b\in\mathbb Q^{n'}$, and a *$\sigma^*$-function* is a composition of finitely many $\sigma$-functions.

A Turing machine $M$ has tape alphabet $\Sigma=\{0,1,\dots,n-1\}$ and internal states $Q=\{0,1,\dots,m-1\}$, works on a doubly infinite tape and halts exactly when its internal state is $0$. A configuration is a triple $(w_1,w_2,q)\in C=\Sigma^\omega\times\Sigma^\omega\times Q$, where $\Sigma^\omega$ is the set of infinite words over $\Sigma$, $w_1$ is the scanned symbol followed by the symbols to its right, $w_2$ is the word of the symbols to the left of the scanned square, and $q$ is the internal state. A configuration is terminal if $q=0$; otherwise the instruction of $M$ for $q$ and the scanned symbol (a symbol to print, a shift of the tape by at most one square and a new state) turns it into its successor.

**Lemma (Blondel, Bournez, Koiran and Tsitsiklis).** For every Turing machine $M$ with configuration space $C$ there are a $\sigma^*$-function $g_M:\mathbb R^2\to\mathbb R^2$, a map $\nu':[0,1]^2\to C$ and sets $N_\infty\subset N_1\subset[0,1]^2$ and $N_1^{\neg\mathrm{term}}\subset N_1$ such that:

1. $g_M(N_\infty)\subseteq N_\infty$ and $\nu'(N_\infty)=C$;
2. $N_1$ and $N_1^{\neg\mathrm{term}}$ are each the Cartesian product of two finite unions of closed intervals of $\mathbb R$, and $N_1^{\neg\mathrm{term}}$ is at positive distance from the origin $(0,0)$;
3. for $x\in N_1$, the configuration $\nu'(x)$ is nonterminal if and only if $x\in N_1^{\neg\mathrm{term}}$;
4. for every $x\in N_1^{\neg\mathrm{term}}$, the configuration $\nu'(g_M(x))$ is the successor of $\nu'(x)$.

The map $\nu'$ decodes points of the square as configurations, so on $N_1^{\neg\mathrm{term}}$ one step of $g_M$ performs one step of $M$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vincent D. Blondel, Olivier Bournez, Pascal Koiran and John N. Tsitsiklis, "The stability of saturated linear dynamical systems is undecidable", *Journal of Computer and System Sciences* 62(3), 2001, pp. 442–462, <https://doi.org/10.1006/jcss.2000.1737>; read in the authors' copy at <https://www.lix.polytechnique.fr/~bournez/load/Papier-JCSS-1999.pdf>: Section 2 (the saturation $\sigma$ and $\sigma$-functions with rational coefficients), Section 3 (Turing machines, configurations and the successor function), Section 4 (closed boxes and $\sigma^*$-functions) and Lemma 4.3 (the statement above).
