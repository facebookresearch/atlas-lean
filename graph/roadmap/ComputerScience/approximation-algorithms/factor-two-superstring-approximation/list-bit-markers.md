# Bit encoding of a list with element and end markers

Let $A$ be a type and let $e$ assign a finite bit string to each element of $A$.
For a finite list $x$ of elements of $A$, define its bit string $L_e(x)$ by

$$
L_e([]) = 1, \qquad L_e([a] \mathbin{+\!+} y) = 0\,e(a)\,L_e(y).
$$

Here $[]$ is the empty list, $[a]$ is the singleton list with entry $a$ of type $A$, and $\mathbin{+\!+}$ concatenates lists. The list $y$ may be empty.
On the right, $0$ and $1$ denote single bits and juxtaposition concatenates bit strings.

## Depends on

None.

## Proof depends on

None.

## Sources

- [*Superstring.lean*, `encodeList`, lines 12 to 14](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Superstring.lean#L12-L14).
