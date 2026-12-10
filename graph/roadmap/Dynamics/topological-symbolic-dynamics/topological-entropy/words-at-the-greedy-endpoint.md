# Which words does the endpoint add to a real-base shift?

Fix $\beta>1$. On $[0,1)$, write $T(x)=\beta x-\lfloor\beta x\rfloor$ and let $D(x)$ be the greedy digit sequence, with $j$th digit $\lfloor\beta T^{j-1}(x)\rfloor$ for $j\ge1$. Starting separately at $y_0=1$, set $q_j=\lfloor\beta y_{j-1}\rfloor$ and $y_j=\beta y_{j-1}-q_j$. This gives the [endpoint word](../../low-dimensional-dynamics/interval-maps-and-digit-laws/endpoint-orbit-and-real-base-dilation.md) $q$, with any trailing zeroes included.

**A compact shift.** Benoist and Paulin use the alphabet $\Lambda=\{0,\ldots,\lfloor\beta\rfloor\}$, including its last digit even when $\beta$ is an integer. Let $X_\beta$ consist of the one-sided sequences over $\Lambda$ for which every suffix, including the sequence itself, is at most $q$ in lexicographic order. This is a compact set in the product topology, preserved by the left shift $\sigma$. The map $D:[0,1)\to X_\beta$ is injective.

Let $p_n$ count length-$n$ prefixes in $X_\beta$. Then $p_1=\lfloor\beta\rfloor+1$ and, for $n\ge2$,

$$
p_n=1+q_n+\sum_{j=1}^{n-1}q_j p_{n-j}.
$$

For $n\ge1$, $p_n\le p_1 n\beta^n$ and $p_n^{1/n}\to\beta$. The shift on $X_\beta$ has topological entropy $\log\beta$.

For the golden base $\beta=(1+\sqrt5)/2$, the word $q$ starts with two ones and then has only zeroes. In $X_\beta$ two successive ones force all following digits to be zero. They never occur on the support of the image under $D$ of the absolutely continuous invariant probability for $T$. That support is the no-$11$ shift; for its Parry measure see [Entropy-maximising transitions on allowed paths](../../ergodic-theory/entropy-of-factors-and-processes/entropy-maximising-transition-laws.md).

## Expansion

A good expansion would compare $D([0,1))$, its closure and $X_\beta$. How does the left limit of $D(x)$ at $1$ compare with $q$? When do the three sets have the same finite prefixes, and when do their infinite sequences differ? Which of the differences can carry invariant mass?

## Depends on

- [The one-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Topological entropy](topological-entropy.md)
- [The greedy interval coding and its endpoint](../../low-dimensional-dynamics/interval-maps-and-digit-laws/endpoint-orbit-and-real-base-dilation.md)

## Proof depends on

- [Entropy-maximising transitions on allowed paths](../../ergodic-theory/entropy-of-factors-and-processes/entropy-maximising-transition-laws.md), for the golden-base support identification.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=115), 2010 PDF, E.11.63. The endpoint word and compact shift are in II.1–2, p. 115 (indications p. 120); the prefix counts and entropy are in II.3(a–d), pp. 115–116 (indications pp. 120–121). See III.2(c) and IV.1(a), p. 116, for the interval law and coding, and IV.3(a,c), p. 116, with the [indications on p. 123](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=123), for the golden-base shift and the support of the image law.
