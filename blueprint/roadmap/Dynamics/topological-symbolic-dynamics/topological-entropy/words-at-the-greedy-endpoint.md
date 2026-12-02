# Which words does the endpoint add to a real-base shift?

Fix a real base $\beta>1$. For $0\le x<1$, let $D(x)$ be the infinite word of floor digits obtained by iterating $T(x)=\beta x-\lfloor\beta x\rfloor$: the digit at each step is $\lfloor\beta x\rfloor$ at the current point. There are two words associated with $1$. Let $q$ be the floor expansion started separately at $1$, retaining trailing zeroes, and let $a=\lim_{x\uparrow1}D(x)$ in the topology of finite prefixes. Write $\sigma$ for the one-sided left shift and compare words lexicographically.

On the alphabet $A=\{0,\ldots,\lceil\beta\rceil-1\}$, a word $w$ belongs to the set $G=D([0,1))$ of realised names exactly when $\sigma^k w<a$ for every $k\ge0$ (Parry’s criterion). Its closure $Y=\overline G$ consists of the words satisfying $\sigma^k w\le a$ for every $k\ge0$. On the course alphabet $\Lambda=\{0,\ldots,\lfloor\beta\rfloor\}$, Benoist and Paulin’s space $X$ instead consists of the words satisfying $\sigma^k w\le q$ for every $k\ge0$.

Thus $Y\setminus G$ consists exactly of the words in $Y$ with a suffix equal to $a$, including $a$ itself. If $q$ does not terminate, then $a=q$ and $X=Y$. If $q$ terminates, then $X\setminus Y$ consists exactly of the words in $X$ with a suffix equal to $q$, including $q$ itself. In both cases the two compact shift spaces have the same topological entropy: $h_{\rm top}(\sigma|_Y)=h_{\rm top}(\sigma|_X)=\log\beta$.

## Two endpoint words, three sets of names

Binary greediness gives $0$ and $1$ as digits on $[0,1)$. Approaching $1$ from the left gives the limiting name $111\ldots$, which is not the greedy name of any point of that interval. Starting the same floor recursion **at** $1$ instead gives $2000\ldots$. A lexicographic bound using this second word admits $102000\ldots$ as well. These are two different ways to acquire a name not realised on the interval. Only the second can add *finite* words beyond those seen on the interval.

Fix $\beta>1$ and $T(x)=\{\beta x\}$ on $[0,1)$. Write $D(x)_j=\lfloor\beta T^{j-1}x\rfloor$ for $j\ge1$. The alphabet actually used is $A=\{0,\ldots,\lceil\beta\rceil-1\}$. To form the book's endpoint word $q=d_\beta(1)$, **separately** start at $y_0=1$ and take $q_j=\lfloor\beta y_{j-1}\rfloor$, $y_j=\beta y_{j-1}-q_j$. Keep trailing zeroes. This calculation is not an itinerary starting in the original half-open system. Comparing two initial values, equal digits multiply their remainder difference by $\beta$ at each step, and the first unequal digits are in the same order as the values. Distinct initial values cannot agree forever because the remainders are bounded. In particular every $D(x)<q$, and $\sigma^k q=D(y_k)<q$ for $k\ge1$, where $\sigma$ deletes the first digit. All comparisons of words below are lexicographic.

The other endpoint word is $a=d_\beta^*(1)=\lim_{x\uparrow1}D(x)$ in the topology of finite prefixes. If $q$ does not terminate, $a=q$: every finite matching interval reaches up to $1$ from the left. If the last nonzero digit of $q$ is $q_m$, write $b=q_1\cdots q_m$. Just below $1$ the first $m-1$ digits persist, the $m$th drops by one, and the new remainder tends to $1$ from the left. Repeating this observation gives

$$
q=b0^\infty,\qquad a=\big(q_1\cdots q_{m-1}(q_m-1)\big)^\infty.
$$

Thus $a$ always has infinitely many nonzero digits. In the terminating case this includes $m=1$: the base is then an integer at least two.

With the usual alphabet $A$ for the first two spaces and the book's alphabet $\Lambda=\{0,\ldots,\lfloor\beta\rfloor\}$ for the third, the tests are

$$
\begin{aligned}
G=D([0,1))&=\{w\in A^{\mathbb N}:\sigma^k w<a\ \text{for all }k\ge0\},\\
Y=\overline G&=\{w\in A^{\mathbb N}:\sigma^k w\le a\ \text{for all }k\ge0\},\\
X&=\{w\in\Lambda^{\mathbb N}:\sigma^k w\le q\ \text{for all }k\ge0\}.
\end{aligned}
$$

The first equivalence is Parry's admissibility criterion, used here in the formulation of Li and Li cited below. Testing just the initial word is not enough. For the second equivalence a strict violation has a finite witness, so the weak tests define a closed set containing $G$. Conversely, truncate a word satisfying the weak tests and pad with zeroes. Every suffix now satisfies the strict test: if the retained digits tie the prefix of $a$, the zero tail is strictly smaller because a later digit of $a$ is positive. These truncations belong to $G$ and converge to the original word. Thus $G$ and $Y$ have identical finite prefixes, but their infinite names differ by exactly the allowed preimages of $a$:

$$
Y\setminus G=\bigcup_{k\ge0}(\sigma|_Y)^{-k}\{a\}.
$$

The term $k=0$ includes $a$ itself. The weak-$q$ tests likewise make $X$ compact and forward invariant; $q\in X$ by the comparison of its suffixes above. Since $a\le q$, $Y\subseteq X$.

## Counting a first disagreement

Let $p_n$ be the number of length-$n$ prefixes in $X$, with $p_0=1$. One prefix agrees with $q$ throughout. In all others there is a first smaller digit at some position $j\le n$. There are $q_j$ choices there and **every** allowed tail can follow. Indeed, a suffix starting at or before the changed digit is strictly smaller than the corresponding suffix of $q$ at that digit, and that suffix of $q$ is itself at most $q$. Suffixes starting after the change already obey the bound. This proves the exact formula

$$
p_n=1+\sum_{j=1}^n q_j p_{n-j}.
$$

For comparison, the [interval branch count](../../low-dimensional-dynamics/interval-maps-and-digit-laws/endpoint-orbit-and-real-base-dilation.md) gives $c_0=1$ and $c_n=\mathbf1_{\{y_n>0\}}+\sum_{j=1}^n q_j c_{n-j}$ for the prefixes actually seen in $G$. Points matching the first $n$ endpoint digits form the interval $[\sum_{j=1}^n q_j\beta^{-j},1)$ of length $\beta^{-n}y_n$, empty when $y_n=0$. A first smaller digit at $j$ gives a whole branch onto $[0,1)$ for $T^j$, so the tail is free among **realised** prefixes. In the book's $X$, by contrast, $q$ itself supplies the matching prefix even when the interval has vanished. In the terminating case subtracting the recursions gives $p_n-c_n=0$ for $n<m$ and $p_n-c_n=p_{n-m}$ for $n\ge m$: with these zero initial differences, the difference sequence obeys the $p$ recursion shifted by $m$.

The identity $1=\sum_{j\ge1}q_j\beta^{-j}$ follows by retaining the remainder $\beta^{-n}y_n$ and taking the limit. Induction gives $p_n\le(n+1)\beta^n$: each term with $j\ge1$ uses $p_{n-j}\le n\beta^{n-j}$. In the other direction the $c_n$ intervals cover unit length and none is longer than $\beta^{-n}$ because $T^n$ has slope $\beta^n$ there. Consequently

$$
\beta^n\le c_n\le p_n\le(n+1)\beta^n.
$$

On either compact shift the first-letter partition is clopen. Its length-$n$ join is the disjoint cover by the nonempty prefix cylinders, so its cover entropy is the logarithmic word growth rate. This computes the full topological entropy: every finite open cover is refined by some fixed prefix length $r$ by compactness and the cylinder basis; its length-$n$ join is then refined by the length-$(n+r-1)$ cylinders. Both $Y$ and $X$ therefore have entropy $\log\beta$. No compact variational principle for the discontinuous interval map is needed.

## Which points are extra?

If $q$ does not terminate, $a=q$ and $X=Y$, **not** $X=G$: the weak test still admits $q$ itself. Suppose now $q=b0^\infty$ terminates. No interval itinerary contains $b$, since its suffix at that occurrence would lie in the empty matching interval. Conversely, every finite prefix in $X$ avoiding $b$ is realised on the interval: it either matches a proper prefix of $b$ with nonempty matching interval, or has a first smaller digit no later than $m$. Use the corresponding complete branch and realise its shorter suffix by induction. Thus $Y$ is precisely the part of $X$ avoiding $b$ everywhere. This is avoidance **inside $X$**, not generally a description by a single forbidden word on the unrestricted alphabet. Equivalently, strict inequality against $q$ on every suffix now tests membership in $Y$, not in $G$.

In $X$ an occurrence of $b$ forces all later digits to be zero. Hence

$$
X\setminus Y=\bigcup_{k\ge0}(\sigma|_X)^{-k}\{q\}\qquad(q=b0^\infty).
$$

These are *allowed* predecessors, not every possible prefix followed by $q$. More explicitly, the prefixes that can precede $q$ are exactly the concatenations of blocks $q_1\cdots q_{j-1}d$ with $1\le j\le m$ and $0\le d<q_j$, including the empty concatenation. Each such block freely accepts an $X$-tail by the first-disagreement argument. Conversely, if a name begins before an occurrence of $q$, peel off its first smaller block. That block cannot cross the start of the occurrence: the suffix beginning there would then be strictly smaller than the corresponding suffix of $q$, hence strictly smaller than $q$ itself. Continuing reaches the occurrence. An extra *finite* prefix is detected only once it actually contains $b$.

Every point of $X\setminus Y$ is isolated by the prefix ending at the forced $b$, and reaches $0^\infty$ without being that fixed point. The converse fails: $0^\infty$ and other terminating greedy names are not surplus. For any invariant probability on $X$, each $\sigma^{-n}\{0^\infty\}$ has the same mass as the fixed singleton. Their increasing union therefore has no mass outside it. This proves nullity for the **transient extras $X\setminus Y$**, not for $Y\setminus G$: when $a$ is periodic its orbit carries an invariant probability on $Y\setminus G$.

**Integer base $d\ge2$.** Here $q=d0^\infty$ but $a=(d-1)^\infty$. On the usual alphabet $Y$ is the full $d$-shift; $G$ omits exactly the eventually-$(d-1)$ names. On the book alphabet $X$ additionally allows a digit $d$ followed only by zeroes, preceded by any ordinary digits. Thus $c_n=d^n$ and $p_n=1+d+\cdots+d^n$. If one kept the usual alphabet when testing against $q$, the digit $d$ would be unavailable and this surplus would disappear.

**Golden base $\beta=(1+\sqrt5)/2$.** Now $q=110^\infty$ and $a=(10)^\infty$. The space $Y$ is the no-$11$ shift: every such sequence satisfies the weak-$q$ tests, and avoids $b=11$. The actual names $G$ further omit exactly the admissible names with a suffix equal to $(10)^\infty$. In $X\setminus Y$, $0q$ is allowed but $1q$ is not. The earlier result on the golden Parry law concerns $Y$; it is not a pointwise admissibility test for all real bases.

## Expansion of the endpoint comparison

- Distinguish the two expansions of the endpoint and the three all-suffix tests for actual names, their closure, and the book's compact shift.
- Count the book's prefixes by the first smaller digit and compare with the realised interval count, including the finite-endpoint surplus and common entropy rate.
- Identify the two exceptional sets as allowed preimages of different endpoint words; determine which extras necessarily have zero invariant mass.

## Depends on

- [The one-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Topological entropy](topological-entropy.md)

## Proof depends on

- [The endpoint orbit and realised greedy branches](../../low-dimensional-dynamics/interval-maps-and-digit-laws/endpoint-orbit-and-real-base-dilation.md)

## Sources for the endpoint comparison

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*, E.11.63 II–IV](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=115), pp. 115–116 and indications pp. 120–123. Part II uses the weak bound by the floor expansion of $1$, including its trailing zeroes; the golden example on p. 123 distinguishes its space from the support of the interval law.
- W. Parry, *On the β-expansions of real numbers*, Acta Arith. **6** (1960), 401–416. For the external admissibility criterion used above see Y.-Q. Li and B. Li, [*Distributions of full and non-full words in beta-expansions*, arXiv:1705.07277v2](https://arxiv.org/pdf/1705.07277v2#page=2), §2, pp. 2–3, Definition 2.1 and Lemmas 2.2–2.3. The strict test uses the modified infinite expansion $a$; it does not count the prefixes of the book's weak-$q$ enlargement.
