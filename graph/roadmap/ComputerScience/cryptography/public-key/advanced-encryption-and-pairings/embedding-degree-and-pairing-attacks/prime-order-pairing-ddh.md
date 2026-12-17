# A nontrivial prime-order pairing decides Diffie–Hellman triples

Let $r$ be prime, let $G$ be an additive group of order $r$ with generator $P$, and let $H$ be a multiplicative group of order $r$ with identity $1_H$. Write $[k]X$ for the integer multiple of $X$. Suppose $B:G\times G\to H$ is not identically $1_H$ and satisfies $B([m]X,[n]Y)=B(X,Y)^{mn}$ for every $X,Y\in G$ and all integers $m,n$. Then for all integers $a,b,c$,

$$
B([a]P,[b]P)=B(P,[c]P)\quad\Longleftrightarrow\quad c\equiv ab\pmod r.
$$

## Depends on

None.

## Proof depends on

- [The diagonal value of a nontrivial prime-order pairing](prime-order-pairing-diagonal.md)

## Sources

- D. Boneh and M. Franklin, "Identity-based encryption from the Weil pairing", SIAM Journal on Computing 32(3):586–615 (2003), doi:10.1137/S0097539701398521, authors' full version, Section 3, p. 7, "Decision Diffie-Hellman is Easy".
