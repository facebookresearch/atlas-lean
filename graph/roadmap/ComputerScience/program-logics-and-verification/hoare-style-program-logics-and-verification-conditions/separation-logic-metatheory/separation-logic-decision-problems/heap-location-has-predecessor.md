# Heap predecessor predicate

Let $V$ be a countably infinite set of program variables and $L$ a countably infinite set of locations. A memory state $(s,h)$ consists of a store $s:V\to L$ and a partial function $h:L\rightharpoonup L$ with finite domain. For $x\in V$, the predicate $\operatorname{alloc}^{-1}(x)$ holds in $(s,h)$ exactly when some $a\in\operatorname{dom}(h)$ satisfies $h(a)=s(x)$. The predecessor $a$ may equal $s(x)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stéphane Demri, Étienne Lozes and Alessio Mansutti, "The Effects of Adding Reachability Predicates in Quantifier-Free Separation Logic", ACM Transactions on Computational Logic 22(2) (2021), doi:10.1145/3448269, arXiv:1810.05410v2, Section 3.2, satisfaction clause for the predecessor atom.
