# Matching outcomes of two negation calls

Let $a=\operatorname{negate}(i,v)$ and $b=\operatorname{negate}(j,w)$, where $i,j\in\{0,1\}$ and $v,w\in\{0,1,2\}$. Write $s\xrightarrow{a/r}x$ when calling $a$ in state $s$ can return bit $r$ and leave state $x$.

For every legal state $s$ of one `negation` object and every legal path

$$
s\xrightarrow{a/r}x\xrightarrow{b/t}y,
$$

the outcomes satisfy one or more of the following conditions.

- $s\xrightarrow{b/t}y$.
- For some bit $u$ and state $z$, $s\xrightarrow{b/u}z\xrightarrow{a/r}x$.
- For some bit $u$ and state $z$, $s\xrightarrow{b/u}z\xrightarrow{a/r}y$.

In the last two alternatives the reply to $a$ must be the original $r$, while $u$ may differ from $t$.

## Depends on

- [The negation object type](negation-object.md)
- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)

## Proof depends on

None.

## Expansion

Check fresh and upset states and all legal one-slot and two-slot states. Distinguish an exact repeat at occupied slot $1$ from one at slot $0$. Allow either process to name either slot and to use challenge $2$.

## Sources

The matching alternatives are derived here from the linked transition rules for `negation`.
