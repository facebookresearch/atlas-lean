# Communication bound

For a fixed verifier and a finite range with a fixed bitstring encoding, there exists a polynomial $q$ such that for every deterministic strategy, input $x$ and tape of any length, the length of the encoded initial claim plus the total payload bits of all scheduled messages is at most $q(|x|)$.

## Proof

Take one upper bound $C$ on encoded claim length over the finite range. At input length $n$, the $k(n)$ slots each carry at most $w(n)$ bits. Thus $q(n)=C+k(n)w(n)$ is a witness. Local tags and end markers are not transmitted bits.
