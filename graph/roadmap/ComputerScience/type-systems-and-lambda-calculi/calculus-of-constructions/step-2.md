# One-step β-reduction of pseudo-terms

A pseudo-term $t$ reduces in one step to $t'$ when
$t'$ arises from $t$ by contracting one β-redex $(\lambda x{:}A.\,b)\,a$ to $b[x := a]$ anywhere
in $t$: in the function or the argument of an application, in the type annotation or the body of
an abstraction, or in the domain or the codomain of a product. This is the compatible closure of
the β-contraction of Barendregt, *Lambda calculi with types*, Definition 5.1.10(2); it is defined
on all pseudo-terms, typable or not.
