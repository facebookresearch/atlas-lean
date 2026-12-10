# Which words does the endpoint add to a real-base shift?

Fix a real base $\beta>1$ and let $T(x)=\beta x-\lfloor\beta x\rfloor$ on $[0,1)$. The β-expansion of $x\in[0,1)$ is the sequence of digits $\lfloor\beta T^{n-1}(x)\rfloor$, $n\ge1$, in the alphabet $A=\{0,\ldots,\lceil\beta\rceil-1\}$. Sequences are compared lexicographically, and $\sigma$ is the shift, $\sigma(w)_i=w_{i+1}$. Three words are attached to the endpoint $1$:

- Benoist and Paulin's word $q=q_1q_2\cdots$: with $x_0=0$, for $n\ge1$ let $q_n$ be the largest integer $q$ such that $x_n=x_{n-1}+q\beta^{-n}$ satisfies $x_n\le1$. Then $q_1=\lfloor\beta\rfloor$, every $q_n\le\lfloor\beta\rfloor$, and $\sum_{n\ge1}q_n\beta^{-n}=1$.
- Li and Li's β-expansion $\epsilon_1\epsilon_2\cdots$ of $1$: the digit recursion started at $1$, with $T(1)=\beta-\lfloor\beta\rfloor$ and $\epsilon_n=\lfloor\beta T^{n-1}(1)\rfloor$. The Expansion checks that it is the word $q$.
- Li and Li's modified expansion $a$ of $1$: it is $\epsilon_1\epsilon_2\cdots$ when infinitely many $\epsilon_n$ are nonzero, and $\big(\epsilon_1\cdots\epsilon_{m-1}(\epsilon_m-1)\big)^\infty$ when $\epsilon_m\ne0$ and $\epsilon_n=0$ for all $n>m$.

**Parry's criterion**, as Li and Li state it: a sequence $w\in A^{\mathbb N}$ is the β-expansion of some $x\in[0,1)$ if and only if $\sigma^k(w)<a$ for all $k\ge0$.

**The book's compact shift.** Let $\Lambda=\{0,\ldots,\lfloor\beta\rfloor\}$ and $X_\beta=\{\omega\in\Lambda^{\mathbb N\setminus\{0\}}:\sigma^n(\omega)\le q\text{ for all }n\ge0\}$. Benoist and Paulin show that $X_\beta$ is compact and $\sigma(X_\beta)\subseteq X_\beta$; that the β-expansion of every $x\in[0,1)$ lies in $X_\beta$, distinct points having distinct expansions; and that the number $p_n$ of words of length $n$ that occur as prefixes of points of $X_\beta$ satisfies $p_1=\lfloor\beta\rfloor+1$ and $p_n=q_1p_{n-1}+\cdots+q_{n-1}p_1+q_n+1$ for $n\ge2$, with $p_n\le p_1n\beta^n$ and $\lim_{n\to\infty}p_n^{1/n}=\beta$. The topological entropy of $\sigma$ on $X_\beta$ is $\log\beta$. For the golden base $\beta=(1+\sqrt5)/2$ they find $q_1=q_2=1$ and $q_n=0$ for $n\ge3$, and show that the sequences with no two successive digits $1$ form the support of the image, under β-expansion, of the unique $T$-invariant probability absolutely continuous with respect to Lebesgue measure: a subshift of finite type contained in $X_\beta$, on which that image is the Parry measure.

## Expansion

Derived here, not stated by the cited sources: the comparison of the actual names, their closure and the book's shift. A full expansion would split it into three results:

- the two endpoint words and the three all-suffix tests, for the actual names, their closure and the book's compact shift;
- the count of the book's prefixes by the first smaller digit, compared with the realised interval count, with the surplus at a finite endpoint and the common entropy;
- the two exceptional sets as the allowed preimages of the two endpoint words, and which extras have zero mass for every invariant probability.

**Two endpoint words, three sets of names.** Binary greediness gives $0$ and $1$ as digits on $[0,1)$. Approaching $1$ from the left gives the limiting name $111\ldots$, which is not the greedy name of any point of that interval. Starting the same floor recursion **at** $1$ instead gives $2000\ldots$. A lexicographic bound using this second word admits $102000\ldots$ as well. These are two different ways to acquire a name not realised on the interval. Only the second can add *finite* words beyond those seen on the interval.

Write $D(x)$ for the β-expansion of $x\in[0,1)$, so $D(x)_j=\lfloor\beta T^{j-1}x\rfloor$ for $j\ge1$, with digits in $A$. The book's endpoint word $q$ is computed by **separately** starting at $y_0=1$ and taking $q_j=\lfloor\beta y_{j-1}\rfloor$, $y_j=\beta y_{j-1}-q_j$, trailing zeroes kept: with $y_n=\beta^n(1-x_n)$, the largest $q$ with $x_{n-1}+q\beta^{-n}\le1$ is $\lfloor\beta y_{n-1}\rfloor$, so the book's rule and this recursion, which is Li and Li's expansion of $1$, give the same word, and $a$ is the modification of $q$. This calculation is not an itinerary starting in the original half-open system. Comparing two initial values, equal digits multiply their remainder difference by $\beta$ at each step, and the first unequal digits are in the same order as the values. Distinct initial values cannot agree forever because the remainders are bounded. In particular every $D(x)<q$, and $\sigma^k q=D(y_k)<q$ for $k\ge1$.

The modified expansion $a$ is also $\lim_{x\uparrow1}D(x)$ in the topology of finite prefixes. If $q$ does not terminate, $a=q$: every finite matching interval reaches up to $1$ from the left. If the last nonzero digit of $q$ is $q_m$, write $b=q_1\cdots q_m$. Just below $1$ the first $m-1$ digits persist, the $m$th drops by one, and the new remainder tends to $1$ from the left. Repeating this observation gives

$$
q=b0^\infty,\qquad a=\big(q_1\cdots q_{m-1}(q_m-1)\big)^\infty.
$$

Thus $a$ always has infinitely many nonzero digits. In the terminating case this includes $m=1$: the base is then an integer at least two.

Let $G=D([0,1))$ be the set of actual names, $Y=\overline G$ its closure in $A^{\mathbb N}$, and $X=X_\beta$. With the alphabet $A$ for the first two sets and the book's alphabet $\Lambda$ for the third, the tests are

$$
\begin{aligned}
G=D([0,1))&=\{w\in A^{\mathbb N}:\sigma^k w<a\ \text{for all }k\ge0\},\\
Y=\overline G&=\{w\in A^{\mathbb N}:\sigma^k w\le a\ \text{for all }k\ge0\},\\
X&=\{w\in\Lambda^{\mathbb N}:\sigma^k w\le q\ \text{for all }k\ge0\}.
\end{aligned}
$$

The first equivalence is Parry's criterion above; testing just the initial word is not enough. For the second equivalence a strict violation has a finite witness, so the weak tests define a closed set containing $G$. Conversely, truncate a word satisfying the weak tests and pad with zeroes. Every suffix now satisfies the strict test: if the retained digits tie the prefix of $a$, the zero tail is strictly smaller because a later digit of $a$ is positive. These truncations belong to $G$ and converge to the original word. Thus $G$ and $Y$ have identical finite prefixes, but their infinite names differ by exactly the allowed preimages of $a$:

$$
Y\setminus G=\bigcup_{k\ge0}(\sigma|_Y)^{-k}\{a\}.
$$

The term $k=0$ includes $a$ itself. The point $q$ itself lies in $X$, by the comparison of its suffixes above. Since $a\le q$, $Y\subseteq X$.

**Counting a first disagreement.** Let $p_n$ be the number of length-$n$ prefixes in $X$, with $p_0=1$. One prefix agrees with $q$ throughout. In all others there is a first smaller digit at some position $j\le n$. There are $q_j$ choices there and **every** allowed tail can follow. Indeed, a suffix starting at or before the changed digit is strictly smaller than the corresponding suffix of $q$ at that digit, and that suffix of $q$ is itself at most $q$. Suffixes starting after the change already obey the bound. This is Benoist and Paulin's recursion, read with $p_0=1$, and the argument is their indication:

$$
p_n=1+\sum_{j=1}^n q_j p_{n-j}.
$$

For comparison, the [interval branch count](../../low-dimensional-dynamics/interval-maps-and-digit-laws/endpoint-orbit-and-real-base-dilation.md) gives $c_0=1$ and $c_n=\mathbf1_{\{y_n>0\}}+\sum_{j=1}^n q_j c_{n-j}$ for the prefixes actually seen in $G$. Points matching the first $n$ endpoint digits form the interval $[\sum_{j=1}^n q_j\beta^{-j},1)$ of length $\beta^{-n}y_n$, empty when $y_n=0$. A first smaller digit at $j$ gives a whole branch onto $[0,1)$ for $T^j$, so the tail is free among **realised** prefixes. In the book's $X$, by contrast, $q$ itself supplies the matching prefix even when the interval has vanished. In the terminating case subtracting the recursions gives $p_n-c_n=0$ for $n<m$ and $p_n-c_n=p_{n-m}$ for $n\ge m$: with these zero initial differences, the difference sequence obeys the $p$ recursion shifted by $m$.

The identity $1=\sum_{j\ge1}q_j\beta^{-j}$ follows by retaining the remainder $\beta^{-n}y_n$ and taking the limit. Induction gives $p_n\le(n+1)\beta^n$, slightly sharper than the book's $p_1n\beta^n$: each term with $j\ge1$ uses $p_{n-j}\le n\beta^{n-j}$. In the other direction the $c_n$ intervals cover unit length and none is longer than $\beta^{-n}$ because $T^n$ has slope $\beta^n$ there. Consequently

$$
\beta^n\le c_n\le p_n\le(n+1)\beta^n.
$$

On either compact shift the first-letter partition is clopen. Its length-$n$ join is the disjoint cover by the nonempty prefix cylinders, so its cover entropy is the logarithmic word growth rate. This computes the full topological entropy: every finite open cover is refined by some fixed prefix length $r$ by compactness and the cylinder basis; its length-$n$ join is then refined by the length-$(n+r-1)$ cylinders. Both $Y$ and $X$ therefore have entropy $\log\beta$; for $X$ this is the book's computation, which uses the same generator. No compact variational principle for the discontinuous interval map is needed.

**Which points are extra?** If $q$ does not terminate, $a=q$ and $X=Y$, **not** $X=G$: the weak test still admits $q$ itself. Suppose now $q=b0^\infty$ terminates. No interval itinerary contains $b$, since its suffix at that occurrence would lie in the empty matching interval. Conversely, every finite prefix in $X$ avoiding $b$ is realised on the interval: it either matches a proper prefix of $b$ with nonempty matching interval, or has a first smaller digit no later than $m$. Use the corresponding complete branch and realise its shorter suffix by induction. Thus $Y$ is precisely the part of $X$ avoiding $b$ everywhere. This is avoidance **inside $X$**, not generally a description by a single forbidden word on the unrestricted alphabet. Equivalently, strict inequality against $q$ on every suffix now tests membership in $Y$, not in $G$.

In $X$ an occurrence of $b$ forces all later digits to be zero. Hence

$$
X\setminus Y=\bigcup_{k\ge0}(\sigma|_X)^{-k}\{q\}\qquad(q=b0^\infty).
$$

These are *allowed* predecessors, not every possible prefix followed by $q$. More explicitly, the prefixes that can precede $q$ are exactly the concatenations of blocks $q_1\cdots q_{j-1}d$ with $1\le j\le m$ and $0\le d<q_j$, including the empty concatenation. Each such block freely accepts an $X$-tail by the first-disagreement argument. Conversely, if a name begins before an occurrence of $q$, peel off its first smaller block. That block cannot cross the start of the occurrence: the suffix beginning there would then be strictly smaller than the corresponding suffix of $q$, hence strictly smaller than $q$ itself. Continuing reaches the occurrence. An extra *finite* prefix is detected only once it actually contains $b$.

Every point of $X\setminus Y$ is isolated by the prefix ending at the forced $b$, and reaches $0^\infty$ without being that fixed point. The converse fails: $0^\infty$ and other terminating greedy names are not surplus. For any invariant probability on $X$, each $\sigma^{-n}\{0^\infty\}$ has the same mass as the fixed singleton. Their increasing union therefore has no mass outside it. This proves nullity for the **transient extras $X\setminus Y$**, not for $Y\setminus G$: when $a$ is periodic its orbit carries an invariant probability on $Y\setminus G$.

**Integer base $d\ge2$.** Here $q=d0^\infty$ but $a=(d-1)^\infty$. On the usual alphabet $Y$ is the full $d$-shift; $G$ omits exactly the eventually-$(d-1)$ names. On the book alphabet $X$ additionally allows a digit $d$ followed only by zeroes, preceded by any ordinary digits. Thus $c_n=d^n$ and $p_n=1+d+\cdots+d^n$. If one kept the usual alphabet when testing against $q$, the digit $d$ would be unavailable and this surplus would disappear.

**Golden base $\beta=(1+\sqrt5)/2$.** Now $q=110^\infty$ and $a=(10)^\infty$. The space $Y$ is the no-$11$ shift: every such sequence satisfies the weak-$q$ tests, and avoids $b=11$. The actual names $G$ further omit exactly the admissible names with a suffix equal to $(10)^\infty$. In $X\setminus Y$, $0q$ is allowed but $1q$ is not. Benoist and Paulin's golden example, which identifies the support of the image law with the no-$11$ shift, is thus a statement about $Y$; it is no admissibility test for other bases.

## Depends on

- [The one-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Topological entropy](topological-entropy.md)

## Proof depends on

- [The endpoint orbit and realised greedy branches](../../low-dimensional-dynamics/interval-maps-and-digit-laws/endpoint-orbit-and-real-base-dilation.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=115), E.11.63, Parts II and IV, pp. 115–116, with the indications on pp. 120–123: the word $q$ and its sum (II.1, p. 115; indication p. 120), the space $X_\beta$, its compactness and invariance (II.2), the recursion and bounds for $p_n$ and the entropy $\log\beta$ (II.3, pp. 115–116; indications pp. 120–121), the injectivity of β-expansion into $X_\beta$ (IV.1a, p. 116; indication p. 122), and the golden base (IV.3, p. 116; indication p. 123).
- Y.-Q. Li and B. Li, [*Distributions of full and non-full words in beta-expansions*, arXiv:1705.07277v2](https://arxiv.org/pdf/1705.07277v2#page=2), §2, pp. 2–3: the β-expansion of $1$ and the modified expansion $\epsilon^*(1,\beta)$ (p. 3), and Lemma 2.3 (p. 3), Parry's criterion, which they credit to W. Parry, *On the β-expansions of real numbers*, Acta Math. Acad. Sci. Hungar. **11** (1960), 401–416.
