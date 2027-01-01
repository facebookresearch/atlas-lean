# Logics capturing a complexity class

A finite structure is *ordered* if one of the symbols of its vocabulary $\sigma$ is $<$, interpreted as a linear order on the universe. Let $\sigma = \{R_1, \dots, R_p\}$ be relational and let $\mathfrak A$ be a finite $\sigma$-structure whose universe is ordered as $a_1 < \dots < a_n$, by the order of $\mathfrak A$ if it is ordered and by an arbitrarily chosen order otherwise. A $k$-ary relation $R^{\mathfrak A}$ is encoded by the $n^k$-bit string $\mathrm{enc}(R^{\mathfrak A})$ whose $j$-th bit is $1$ if and only if the $j$-th $k$-tuple in the lexicographic order belongs to $R^{\mathfrak A}$, and the structure by

$$\mathrm{enc}(\mathfrak A) = 0^n 1 \cdot \mathrm{enc}(R_1^{\mathfrak A}) \cdots \mathrm{enc}(R_p^{\mathfrak A}).$$

A *property* (Boolean query) is a class of finite structures closed under isomorphism, and it is tested on these encodings.

Let $K$ be a complexity class, $\mathcal L$ a logic and $C$ a class of finite structures. The logic $\mathcal L$ *captures* $K$ on $C$ if

1. for every $\mathcal L$-sentence $\Phi$, testing whether $\mathfrak A \models \Phi$ for $\mathfrak A \in C$ is in $K$, and
2. for every property $P$ of structures from $C$ that can be tested with complexity $K$, there is an $\mathcal L$-sentence $\Phi_P$ such that $\mathfrak A \models \Phi_P$ if and only if $\mathfrak A$ has $P$, for every $\mathfrak A \in C$.

$\mathcal L{+}{<} = K$ states that $\mathcal L$ captures $K$ on the class of ordered finite structures. The page [Is there a logic capturing PTIME?](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/is-there-a-logic-capturing-ptime.md) uses a notion of capturing with an additional effectiveness condition.

## Depends on

- [First-order logic on finite structures and the queries it defines](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/first-order-logic-on-finite-structures.md)

## Proof depends on

None.

## Related topics

- [Binary encoding of ordered finite structures](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/binary-encoding-of-ordered-finite-structures.md), a similar encoding with the prefix $1^n0$ and without the bits of the order.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, page numbers of the author's PDF <https://www.cs.utoronto.ca/~libkin/fmt/fmt.pdf>, Section 6.1, the encoding (6.1) and Definition 6.1, p. 88; Section 9.2, Definition 9.5 and the sentence before it, p. 168; Section 10.4, ordered structures and the notation $\mathrm{LFP}{+}{<}$, p. 192.
