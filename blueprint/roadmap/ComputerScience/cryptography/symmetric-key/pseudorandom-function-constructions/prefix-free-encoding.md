# Prefix-free encoding of messages

For a set $M$ of messages, a set $X$ of blocks and a bound $\ell \in \mathbb{N}$, a *bounded prefix-free encoding* is a map $\mathrm{pf} : M \to X^*$ into finite block sequences that is injective, such that no codeword $\mathrm{pf}(m)$ is a proper prefix of another, and such that every codeword has length at most $\ell$, so that $\mathrm{pf}$ maps $M$ into $X^{\le \ell}$ and its image is a prefix-free set. An empty codeword is allowed, but then it is the codeword of the only message, since it is a proper prefix of every other word.

## Remarks

Bellare, Canetti and Krawczyk (Sections 3 and 4) encode the inputs of the cascade construction to form a prefix-free set, for example by prepending the block count.

## Sources

- M. Bellare, R. Canetti and H. Krawczyk, "Pseudorandom Functions Revisited: The Cascade Construction and its Concrete Security", Proceedings of the 37th Annual Symposium on Foundations of Computer Science (FOCS 1996), IEEE, 1996, pp. 514–523, Section 3 ("Prefix-freeness": inputs encoded to form a prefix-free set, for example by prepending the length) and Section 4.
