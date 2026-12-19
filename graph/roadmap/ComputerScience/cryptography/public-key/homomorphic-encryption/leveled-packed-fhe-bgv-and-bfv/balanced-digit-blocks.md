# Balanced digit blocks in an odd base

Let $p>1$ be an odd integer. Write an integer $z$, of either sign, as
$z=\sum_{h\ge 0}a_h p^h$ with integer digits $-(p-1)/2\le a_h\le(p-1)/2$
and all but finitely many $a_h$ zero. For integers $0\le i\le j$, the
*balanced digit block* of $z$ from position $i$ through position $j$ is

$$
B_p(z;i,j)=\sum_{h=i}^{j}a_h p^{h-i}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Shai Halevi and Victor Shoup, "Bootstrapping for HElib", *Journal of Cryptology* 34, article 7 (2021), [authors' version of 18 October 2020](https://shoup.net/papers/boot.pdf), §2, p. 3, notation for digits and digit blocks.
