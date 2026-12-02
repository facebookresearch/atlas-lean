# Prefix-free encoding of messages

For arbitrary message type $M$, block alphabet $X$
 and natural-number bound $\ell$, an encoding $M \to \operatorname{List}(X)$ is bounded prefix-free
 if it is injective, no codeword is a proper prefix of another, and every codeword has length at
 most $\ell$. Empty codewords are allowed, but by `IsPrefixFree.eq_of_mem_nil` an empty
 codeword precludes any other message.

See Bellare, Canetti and Krawczyk (FOCS 1996), Sections 3–4.
