# The associativity axiom for one function symbol

Let $f$ be a binary function symbol in the signature of an uninterpreted program. The theory for verification modulo associativity of $f$ is the singleton

$$
\mathcal A_f = \{\forall x\,\forall y\,\forall z.\ f(x,f(y,z))=f(f(x,y),z)\}.
$$

This axiom constrains the interpretation of $f$ on the whole data domain. It imposes no associativity requirement on other function symbols.

## Depends on

- [Verification of uninterpreted programs modulo axioms](verification-modulo-axioms.md)

## Proof depends on

None.

## Sources

- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, [*What’s Decidable About Program Verification Modulo Axioms?*](https://doi.org/10.1007/978-3-030-45237-7_10), TACAS 2020, Part II, LNCS 12079, pp. 158–177: §§3.1 and 3.3 (signature and models), §6.1, equation (4), p. 171 (the singleton theory).
