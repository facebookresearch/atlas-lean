# Quotiented key recovery from bucket and quotient

This page concerns hash tables that store canonical $k$-mer codes in buckets. The bucket is chosen by a bijective hash reduced modulo the number of buckets, and the question is how much of each key a slot must actually store.

Encode nucleotides as $A \mapsto 0$, $C \mapsto 1$, $G \mapsto 2$, $T \mapsto 3$, read a $k$-mer as a base-4 integer, and define its **canonical code** as the maximum of the codes of the $k$-mer and of its reverse complement. The keys are canonical codes $x$ in $K = \{0, \dots, 4^k - 1\}$, each a $2k$-bit word. Let $g$ be a bijection of $K$, such as the affine map $g_{a,b}$ of [Affine k-mer hash bijection and its inverse](affine-k-mer-hash-bijection-and-its-inverse.md). The table has $p$ buckets, numbered $0, \dots, p-1$, and a key can be placed by any one of $h$ hash functions of this form. A slot stores data that identify the key, the choice of hash function, and the value (the species annotation of the key). Here $u \bmod p$ is the remainder of $u$ on division by $p$, and $\lfloor u/p \rfloor$ is the integer quotient.

**Proposition (quotienting).** With $p$ buckets and bucket function $f(x) = g(x) \bmod p$, the key is recoverable from its bucket index and the quotient $q(x) = \lfloor g(x)/p \rfloor$, since $g(x) = p\, q(x) + f(x)$ and $g$ is invertible. So a slot needs only $\lceil 2k - \log_2 p \rceil$ bits for the key, plus $\lceil \log_2(h+1) \rceil$ bits recording which of the $h$ hash functions placed it, plus the value bits.

## Depends on

- [Affine k-mer hash bijection and its inverse](affine-k-mer-hash-bijection-and-its-inverse.md)

## Proof depends on

- [Affine k-mer hash bijection and its inverse](affine-k-mer-hash-bijection-and-its-inverse.md)

## Expansion

In a $(3,4)$ bucketed Cuckoo table with $k = 25$ and about $1.28 \times 10^9$ buckets, each entry takes $2 + 3 + 20 = 25$ bits (hash choice, species value, quotient).

## Sources

- J. Zentgraf and S. Rahmann, "Fast lightweight accurate xenograft sorting", Algorithms for Molecular Biology 16 (2021), 2, Methods, "Bijective hash functions and quotienting", <https://doi.org/10.1186/s13015-021-00181-w>, PMCID: PMC8017614.
