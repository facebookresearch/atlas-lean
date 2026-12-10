# Which words does the endpoint add to a real-base shift?

Fix a real base $\beta>1$ and let $T(x)=\beta x-\lfloor\beta x\rfloor$ on $[0,1)$. The β-expansion of $x\in[0,1)$ is its sequence of digits $\lfloor\beta T^{n-1}(x)\rfloor$, $n\ge1$. Sequences are compared lexicographically, and $\sigma$ is the shift, $\sigma(w)_i=w_{i+1}$.

**The endpoint word.** Benoist and Paulin attach to the endpoint $1$ the word $q=q_1q_2\cdots$: with $x_0=0$, for $n\ge1$, $q_n$ is the largest integer $q$ such that $x_n=x_{n-1}+q\beta^{-n}$ satisfies $x_n\le1$. Then $q_1=\lfloor\beta\rfloor$, every $q_n\le\lfloor\beta\rfloor$, and $\sum_{n\ge1}q_n\beta^{-n}=1$.

**The book's compact shift.** Let $\Lambda=\{0,\ldots,\lfloor\beta\rfloor\}$ and $X_\beta=\{\omega\in\Lambda^{\mathbb N\setminus\{0\}}:\sigma^n(\omega)\le q\text{ for all }n\ge0\}$. Benoist and Paulin show that $X_\beta$ is compact and $\sigma(X_\beta)\subseteq X_\beta$; that the β-expansion of every $x\in[0,1)$ lies in $X_\beta$, distinct points having distinct expansions; and that the number $p_n$ of words of length $n$ that occur as prefixes of points of $X_\beta$ satisfies $p_1=\lfloor\beta\rfloor+1$ and $p_n=q_1p_{n-1}+\cdots+q_{n-1}p_1+q_n+1$ for $n\ge2$, with $p_n\le p_1n\beta^n$ and $\lim_{n\to\infty}p_n^{1/n}=\beta$. The topological entropy of $\sigma$ on $X_\beta$ is $\log\beta$. For the golden base $\beta=(1+\sqrt5)/2$ they find $q_1=q_2=1$ and $q_n=0$ for $n\ge3$, and show that the sequences with no two successive digits $1$ form the support of the image, under β-expansion, of the unique $T$-invariant probability absolutely continuous with respect to Lebesgue measure: a subshift of finite type contained in $X_\beta$, on which that image is the Parry measure.

## Expansion

A good expansion would compare three sets of names:

- distinguish the two expansions of the endpoint, $q$ and the limit of the β-expansions of points approaching $1$ from the left, and the all-suffix tests for the actual names, their closure, and the book's compact shift;
- count the book's prefixes by the first smaller digit and compare the count with the realised interval count, including the surplus at a finite endpoint and the common entropy rate;
- identify the two exceptional sets as allowed preimages of different endpoint words, and determine which extras necessarily have zero invariant mass.

## Depends on

- [The one-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Topological entropy](topological-entropy.md)

## Proof depends on

- [The endpoint orbit and realised greedy branches](../../low-dimensional-dynamics/interval-maps-and-digit-laws/endpoint-orbit-and-real-base-dilation.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=115), E.11.63, Parts II and IV, pp. 115–116, with the indications on pp. 120–123: the word $q$ and its sum (II.1, p. 115; indication p. 120), the space $X_\beta$, its compactness and invariance (II.2), the recursion and bounds for $p_n$ and the entropy $\log\beta$ (II.3, pp. 115–116; indications pp. 120–121), the injectivity of β-expansion into $X_\beta$ (IV.1a, p. 116; indication p. 122), and the golden base (IV.3, p. 116; indication p. 123).
