# Common stage witnesses for module colimits

Let $L$ be the direct-sum quotient colimit of a directed system of ordinary
$R$-modules, with stage maps $\lambda_i$. Every element of $L$ equals
$\lambda_i(x)$ for some $i$ and $x\in M_i$. Moreover,
$\lambda_i(x)=\lambda_j(y)$ if and only if there is $k\ge i,j$ with
$u_{ik}(x)=u_{jk}(y)$. In particular $\lambda_i(x)=0$ if and only if
$u_{ik}(x)=0$ for some $k\ge i$.

## Proof

A representative in the direct sum has finite support; move all its summands
to a common upper stage and add there. Use the zero of any stage for the empty
support. For equality, move both representatives to one common upper stage.
In the canonically isomorphic congruence model, the difference of those
elements at that stage has zero image. Apply simultaneous eventual vanishing
to the singleton family containing the difference, obtaining a later stage
where it vanishes. Conversely, equality at a later stage implies equality in
the colimit by compatibility. Take $y=0$ at stage $i$ for the last claim.

## Sources

- [Stacks Project, Algebra, common-stage model and eventual vanishing](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L777-L821)

## Depends on

- [Directed systems of ordinary modules](directed-systems-of-ordinary-modules.md)
- [Direct sum quotient model for module colimits](direct-sum-quotient-model-for-module-colimits.md)

## Proof depends on

- [Simultaneous eventual vanishing](../../zero-exact-finite-family.md)
