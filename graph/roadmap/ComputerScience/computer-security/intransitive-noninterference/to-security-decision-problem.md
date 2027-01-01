# The TO-security decision problem

The input consists of a finite deterministic state-observed machine $M$ and a reflexive policy $R$ on its domains. Transitivity is not required. The answer is yes precisely when $M$ is TO-secure for $R$, with the condition tested over **all** finite action sequences, including the empty sequence. In the fixed-policy version the domain set and $R$ are constants and only $M$ is supplied.

**Encoding convention for this page.** Use bitstrings and number each of the four sorts separately from zero. The first five numbers are the sizes of the state, action, domain and observation sets $S,A,D,O$, in that order, and the index of the initial state $s_0$. Next come the full tables of the three functions

$$
\mathrm{step}:S\times A\to S,\qquad
\mathrm{obs}:S\times D\to O,\qquad
\mathrm{dom}:A\to D.
$$

List the output indices in lexicographic order of the arguments. Encode every number $k$ above as $1^k0$. Append one bit per pair in $D\times D$, again in lexicographic order, with $1$ for membership in $R$. For a fixed policy, keep the prescribed domain numbering, require the given domain count to match and omit the policy bits.

Reject any string that does not have exactly this form, has an out-of-range index or fails reflexivity. In particular $S$ cannot be empty. An empty input set for a table requires no entries. There may be no actions; if there are no domains there can be no actions, the observation set may be empty and the security condition is vacuous. Actions and observations with the same index remain distinct symbols in views.

## Depends on

- [TO-security for intransitive information flow policies](to-security-for-intransitive-policies.md)
- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)

## Proof depends on

None.

## Sources

- S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, [*The Complexity of Intransitive Noninterference*](https://cgi.cse.unsw.edu.au/~meyden/research/complexity-ini.pdf), IEEE Symposium on Security and Privacy, 2011, authors' copy, §§II.A–B (policy and machine), §II.F, Definition 4 (security), §IV and §IV.D, Theorem 5 (finite inputs and fixed policy). The bit layout, tags and treatment of malformed inputs are conventions here, not specifications in the paper.
