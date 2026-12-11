# Cyclic compositions with an even or odd number of parts

For a set $A$ of allowed
part sizes, write $J(x)=\sum_{j\in A,\ j>0}x^j$. The cyclic compositions, counted up to
rotation, with an even or odd number of parts have respective generating functions

$$h^A_{2,0}(x)=\tfrac12\sum_{k\ge1}\frac{\varphi(k)}k\log\frac1{1-J(x^k)^2}
+\tfrac12\sum_{r\ge1}\frac{\varphi(2r)}{2r}\log\frac{1+J(x^{2r})}{1-J(x^{2r})},$$



$$h^A_{2,1}(x)=\tfrac12\sum_{r\ge0}\frac{\varphi(2r+1)}{2r+1}
\log\frac{1+J(x^{2r+1})}{1-J(x^{2r+1})}.$$

At degree $n$ these are divisor sums, with $\log(1/(1-y^2))=2L_{2,0}(y)$ and
$\log((1+y)/(1-y))=2L_{2,1}(y)$. Both counts at $n=0$ vanish.

## Sources

- J. P. Bowman, *Compositions with an Odd Number of Parts, and Other Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6, [Corollary 6, p. 11](https://cs.uwaterloo.ca/journals/JIS/VOL27/Bowman/bowman4.pdf#page=11); Theorem 3 and Remark 4, p. 9, give the residue series.
