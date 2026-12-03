# Key-blind difference game

Draw a distinct ordered pair $(x,y)$ and target $\delta$
from `μ` and, independently, a uniform key from a finite nonempty key type. The output is `true`
exactly when $H_k(x)-H_k(y)=\delta$ in the abelian group `T` (Boneh and Shoup, Attack Game 7.3
and Remark 7.3, pp. 268–269, with the minuend listed first).
