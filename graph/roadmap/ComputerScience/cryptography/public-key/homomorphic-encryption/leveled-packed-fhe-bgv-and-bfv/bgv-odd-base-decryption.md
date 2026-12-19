# The odd-base decryption congruence for BGV

Let $p>1$ be any odd integer, let $e>r\ge 1$ be integers and put
$q=p^e+1$. For $z\in\mathbb Z$, let $[z]_q$ be the representative of $z$
modulo $q$ in $[-q/2,q/2)$. Write $B_p(z;i,j)$ for the balanced digit
block with positions $i$ through $j$, counting from zero and giving
position $i$ weight one.

For every $z\in\mathbb Z$ satisfying

$$
|z/q|+|[z]_q|\le (q-1)/2,
$$

the centered residue satisfies

$$
[z]_q\equiv B_p(z;0,r-1)-B_p(z;e,e+r-1)\pmod{p^r}.
$$

## Depends on

- [Balanced digit blocks in an odd base](balanced-digit-blocks.md)

## Proof depends on

None.

## Sources

- Shai Halevi and Victor Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, article 7 (2021), [authors' version of 18 October 2020](https://shoup.net/papers/boot.pdf), §2, p. 3, and §5.1, Lemma 5.1, odd case, pp. 13–14.
