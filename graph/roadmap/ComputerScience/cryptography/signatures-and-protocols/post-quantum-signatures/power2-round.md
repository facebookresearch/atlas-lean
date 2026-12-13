# ML-DSA Power2Round

For nonzero $q$, width $d : \mathbb{N}$ and $r\in\mathbb{Z}_q$,
let $r^+$ be the least nonnegative representative and take the low part to be its centered residue
modulo $2^d$, in $(-2^d/2,2^d/2]$. The high part is the exact quotient of $r^+$ minus that low part
by $2^d$. The pair is returned high part first. At width zero this gives $(r^+,0)$.
See FIPS 204, §7.4, Algorithm 35.
