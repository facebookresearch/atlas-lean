# The parameterized leads-to verification problem

An instance consists of a positive domain size $M$, the action table $A$ of a deterministic, self-disabling symmetric unidirectional ring protocol on $D=\{0,\ldots,M-1\}$, and two relations $r,q\subseteq D^2$. The question is whether this protocol satisfies $R\leadsto Q$ for the conjunctive predicates specified by $r$ and $q$. The same input must work for every finite ring size $N>1$. The size $N$ is not an input, and $M$ may vary between instances.

**Encoding convention.** Use natural numbers whose binary digits, most significant first, are $M$ ones and a zero followed by the membership tables of $A,r,q$ in that order. Each table has one bit per tuple in increasing lexicographic order, with one denoting membership. The lengths are $M^3,M^2,M^2$ respectively. Only codes of valid instances are inputs.

## Depends on

- [Symmetric unidirectional ring protocols](symmetric-uni-ring-protocol.md)
- [The leads-to property on symmetric rings](leads-to-property.md)

## Proof depends on

None.

## Sources

- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=98), FMCAD 2019, pp. 78–86, opening of §III and Problem III.1, p. 81 (input and question). The bit representation is a convention of this page.
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://arxiv.org/pdf/1905.09726v1), arXiv:1905.09726v1 (2019), Problem 3.1, p. 6 (verification with a given protocol).
