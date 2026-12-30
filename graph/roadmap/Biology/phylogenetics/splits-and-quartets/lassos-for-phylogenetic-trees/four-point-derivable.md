# Four-point extension rule

Start with each input cord and its observed
value. For four distinct leaves $x,y,u,z$, use the obtained values on the other
five cords to infer the value on $xz$ whenever

$$d(x,y)+d(u,z)\lt d(x,u)+d(y,z).$$

The inferred value is $d(x,u)+d(y,z)-d(y,u)$. The closure consists of all
unordered pairs with values obtainable in finitely many such steps; the rule
does not query the input distance function at the missing pair.

## Sources

- [K. T. Huber and M. Steel, *Reconstructing fully-resolved trees from triplet cover distances* (§5) (not read; unverified)](<https://arxiv.org/abs/1209.2391>).
