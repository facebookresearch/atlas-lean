# Sensitivity of random monotone DNFs at a fixed input

Form $s$ monotone terms by choosing $w$ indices per term independently with replacement
from $n$ variables, then take their disjunction. Write $A$ for the true input positions,
$a=|A|$, and $H(b)=(n^w-b^w)^s$. There are $H(a)$ ordered formula draws returning false.
Over all draws, the sum of the numbers of pivotal coordinates is
$(n-a)(H(a)-H(a+1))+a(H(a-1)-H(a))$. A coordinate is pivotal if toggling it changes the
output. Each natural subtraction means $\max\{u-v,0\}$ for its operands $u,v$; a missing
neighboring layer contributes zero. The formula also counts empty terms and empty DNFs.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 4.18(a–d), pp. 109–110, defines random monotone terms sampled with replacement and asks questions in a specified asymptotic width and size regime. The fixed-input counts and first-moment identities for the parameters stated here are proved here.
