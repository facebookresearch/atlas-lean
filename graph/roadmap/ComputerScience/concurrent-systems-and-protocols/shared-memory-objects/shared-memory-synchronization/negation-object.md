# The negation object type

The type `negation` has operations $\operatorname{negate}(i,v)$ with $i \in \{0,1\}$ and $v \in \{0,1,2\}$. Responses are bits. Besides the states *fresh* and *upset*, a state consists of two slots indexed by $0$ and $1$. Each is empty or holds a pair $(v_i,u_i)$ of an input in $\{0,1,2\}$ and a bit. At least one slot is occupied. When both are occupied, $v_0=v_1$ if and only if $u_0\ne u_1$.

The transitions for $\operatorname{negate}(i,v)$ are as follows:

- From fresh, return either bit $u$, fill slot $i$ with $(v,u)$ and leave the other slot empty.
- From upset, return either bit and stay upset.
- In a slot state with slot $i$ empty, fill it with $(v,u)$, leaving slot $1-i$ unchanged. Return $u$, which equals $u_{1-i}$ if $v\ne v_{1-i}$ and $1-u_{1-i}$ otherwise.
- If slot $i$ is occupied and $i=1$ and $v=v_1$, return $u_1$ without changing the state. In every other case with slot $i$ occupied, enter the upset state and return either bit.

## Depends on

- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Prefix-closed and total sequential specifications](../sequential-specifications-of-objects.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §4.1, pp. 8–10, Figure 4.1.
