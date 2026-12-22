# Multidimensional privileges choice functions

In [college admission with multidimensional privileges](college-admission-with-multidimensional-privileges.md), let there be $k$ privileges, so that privilege vectors lie in $\{0,1\}^k$, and give each vector $t = (t^1, \dots, t^k)$ the *binary value* $v(t) = \sum_{i=1}^k t^i 2^{i-1}$. Let program $p$ have reserved-seat numbers $q^t_p \ge 0$ with $\sum_{t \in \{0,1\}^k} q^t_p = q_p$; the $q^0_p$ seats for the zero vector are its unreserved seats. For $Y \subseteq X$, the seats of $Q^t_p$ rank the contracts of $Y_p$ as follows:

- first the contracts whose vector is at least $t$, that is $\bigcup_{t' \ge t} Y_{p,t'}$;
- then the remaining contracts, in decreasing order of the binary value of their vector, a vector's contracts forming one class.

Within a class, $(s, p, t')$ ranks above $(s', p, t'')$ if $\theta_p(s) > \theta_p(s')$, or $s = s'$ and $v(t') > v(t'')$. A *multidimensional privileges choice function* $C^{MCF}_p$ is the slot-by-slot choice of $p$ whose slots are its $q_p$ seats, in some order of precedence, each with the ranking of its group $Q^t_p$ and with every contract of $p$ ranked above the null contract.

The source orders vectors by "the number in the binary base that they represent". The proofs that use it need only that $t \le t'$ componentwise implies $v(t) \le v(t')$, with equality only when $t = t'$.

## Depends on

- [College admission with multidimensional privileges](college-admission-with-multidimensional-privileges.md)

## Proof depends on

None: a definition has no proof.

## Informally uses

- [Matching with slot-specific priorities](../slot-specific-priorities/matching-with-slot-specific-priorities.md): the slot-by-slot choice, each seat in its order of precedence taking the available contract it ranks highest.

## Sources

- Orhan Aygün and Inácio Bó, "College admission with multidimensional privileges: The Brazilian affirmative action case", American Economic Journal: Microeconomics (2021), Section VI.A, the slot-specific priorities of the multidimensional privileges choice function; read in the authors' accepted manuscript. <https://doi.org/10.1257/mic.20170364>
