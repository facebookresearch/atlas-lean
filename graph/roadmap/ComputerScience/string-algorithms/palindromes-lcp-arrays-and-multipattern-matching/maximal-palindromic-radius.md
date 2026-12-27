# Maximal palindromic radius

For a word $w$ of length $n$ over any alphabet, centers are
$0 \le c \le 2n$. An even $c$ is the gap before index $c/2$ (after the last letter if $c=2n$),
and an odd $c$ is the letter at index $(c-1)/2$. The radius is the largest natural number $k$
for which the half-open factor $w[\lfloor c/2\rfloor-k,\,\lceil c/2\rceil+k)$ lies in $w$
and is a palindrome. Its length is $2k+(c\bmod 2)$. Radius zero is admissible at every center:
it gives the empty factor at a gap and a singleton at a letter, so the empty word has one center
with radius zero. See Apostolico, Breslauer, and Galil, “Parallel detection of all palindromes in a
string,” §1, for the even and odd radii.

Write $\mathrm{rad}_w(c)$ for this radius. The function $c \mapsto \mathrm{rad}_w(c)$ gives
all $2n+1$ maximal palindromic radii of $w$.

## See also

- [Characterization of the maximal radius](is-greatest-maximal-palindromic-radius.md)
- [The center of a palindromic factor](palindromic-factor-radius.md)
- [Recovering a longest palindromic factor](longest-palindromic-factor-of-maximal-ce.md)
