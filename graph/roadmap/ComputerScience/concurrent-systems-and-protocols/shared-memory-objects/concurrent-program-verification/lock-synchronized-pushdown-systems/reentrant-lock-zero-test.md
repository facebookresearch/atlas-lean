# A three-lock handshake tests a reentrant lock count for zero

Let $l,r,t$ be three distinct reentrant locks and let $c\in\mathbb N_0$. Start the first thread at the beginning of a path holding one instance of $r$ and $c$ instances of $l$, and start the second at the beginning of its path holding one instance of $t$. All other counts are zero. The threads have only the following path edges, with labels read from left to right:

$$
\begin{aligned}
&\operatorname{acq}(t)\,\operatorname{rel}(r)\,\operatorname{acq}(l)\,\operatorname{rel}(t)\,\operatorname{acq}(r)\,\operatorname{rel}(l),\\
&\operatorname{acq}(l)\,\operatorname{rel}(t)\,\operatorname{acq}(r)\,\operatorname{rel}(l)\,\operatorname{acq}(t)\,\operatorname{rel}(r).
\end{aligned}
$$

A legal interleaving completes both paths if and only if $c=0$. At joint completion the two threads again hold one instance of $r$ and one instance of $t$, respectively, and $l$ is free.

## Depends on

- [Interleaving semantics for finite-state threads with reentrant locks](reentrant-lock-interleaving.md)

## Proof depends on

None.

## Sources

- Rémi Bonnet, Rohit Chadha, P. Madhusudan, and Mahesh Viswanathan, "Reachability under Contextual Locking", Logical Methods in Computer Science 9(3), Article 21 (2013), doi:10.2168/LMCS-9(3:21)2013, arXiv:1308.2349v3, Section 4.2, proof of Lemma 4.1, pp. 14–15, zero-test handshake.
