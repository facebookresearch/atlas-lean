# Infinite correspondence for nine pairs of nonempty binary words is undecidable

Take nine ordered pairs $(u_i,v_i)$, $1\le i\le 9$, of **nonempty** finite words on the alphabet $\{0,2\}$. For an infinite sequence $w=w_1w_2\cdots$ of indices in $\{1,\ldots,9\}$, let $u(w)=u_{w_1}u_{w_2}\cdots$ and $v(w)=v_{w_1}v_{w_2}\cdots$ be the infinite concatenations. This is an instance of the infinite Post correspondence problem whose two morphisms send each index $i$ to the nonempty words $u_i$ and $v_i$.

No multi-stack machine decides, given the nine pairs, whether some infinite index sequence $w$ satisfies $u(w)=v(w)$. The number of pairs ($9$) and the alphabet $\{0,2\}$ are fixed; only the words vary.

**Coding convention.** An input is a natural number in binary: an initial $1$ followed by the payload, with zero invalid. The payload lists $u_1,v_1,\ldots,u_9,v_9$ in order, each word of length $m>0$ given by $1^m0$ and then $m$ bits ($0$ for digit $0$, $1$ for digit $2$). Incomplete records and trailing bits are invalid, and invalid codes do not count as yes-instances.

## Depends on

- [The infinite Post correspondence problem](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The proof follows the construction in the proof of Lemma 2 of Halava and Harju, whose morphisms send every letter to a nonempty word over a four-letter alphabet, rather than the statement of [The infinite Post correspondence problem is undecidable for instances of size 9](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem-is-unde.md), which allows erasing morphisms. That construction starts from a semi-Thue system with three rules whose termination problem is undecidable (their Theorem 1, a result of Matiyasevich and Sénizergues). A good expansion links a page for that termination result under `## Proof depends on`, together with the coding of the four target letters by distinct two-digit blocks over $\{0,2\}$.

## Sources

- Nathanaël Fijalkow, Engel Lefaucheux, Pierre Ohlmann, Joël Ouaknine, Amaury Pouly and James Worrell, *On the Monniaux Problem in Abstract Interpretation*, authors’ [arXiv:1907.08257v1](https://arxiv.org/pdf/1907.08257v1) (2019), §4.1, pp. 10–11 (the problem for nine pairs of nonempty words on $\{0,2\}$, stated to be undecidable with a citation of Halava and Harju). The [arXiv listing](https://arxiv.org/abs/1907.08257v1) links the [SAS 2019 proceedings chapter](https://doi.org/10.1007/978-3-030-32304-2_9), *Static Analysis*, LNCS 11822, pp. 162–180 (not read; unverified).
- Vesa Halava and Tero Harju, [*Undecidability of infinite Post correspondence problem for instances of size 9*](https://www.numdam.org/item/10.1051/ita:2006039.pdf), *RAIRO Theoretical Informatics and Applications* 40 (2006), Theorem 1, p. 553, Lemma 2 and its proof, and Corollary 2, pp. 555–556 (instances of size 9 built from a three-rule semi-Thue system, with a four-letter target alphabet).
