# Differential uniformity of a binary map

Differential uniformity is the largest entry in a **count** table after deleting the zero input-difference row. It is an integer, not a probability, and the output difference zero is not deleted.

Let $V_j=\mathbb F_2^j$, let $n,m\ge1$, and take any $S:V_n\to V_m$. For $a\in V_n$, $b\in V_m$, write $d_S(a,b)$ for the number of inputs $x$ with $S(x+a)+S(x)=b$; the two additions are in the respective vector spaces. Define

$$
\delta(S)=\max\{d_S(a,b):a\in V_n\setminus\{0\},\ b\in V_m\}.
$$

The finite set over which the maximum is taken is nonempty. For $m=n$, the predicate *almost perfect nonlinear* (APN) means $\delta(S)=2$. An **APN permutation** additionally requires $S$ to be bijective; this is not part of the APN predicate. As a normalization check, for the identity on $V_n$, $\delta(S)=2^n$, not one.

## Depends on

- [Differential transition probability and differential characteristics](../neural-differential-cryptanalysis/differential-transition-probability.md)

## Proof depends on

None.

## Sources

- [Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), §§3.4 and 11.3 (differential uniformity and APN functions).
