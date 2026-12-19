# The ground-cast calculus $\lambda^{B\prime}$ with explicit wrappers

Consider the two variants of the calculus $\lambda^{B\prime}$ of Siek and Chen, with the rules of release v2.1 of the Agda proof accompanying their article; the Remarks note where the printed article differs. Write $M : \Gamma \vdash A$ for a term of type $A$ in a finite list of types $\Gamma$. A variable has the type at its index in the list, counting from zero at the newest entry.

**Types and terms.** Types are base types, the unknown type $?$ and the types $A \to B$, $A \times B$, $A+B$. The base types are those of natural numbers, integers, Booleans, a singleton type, the empty type and a type $\mathsf{Blame}$ whose constants are natural-number labels without a sign. Constants denote elements of these types or curried functions taking base arguments and returning a base result. Casts and errors carry blame labels. Each label $p$ has a complement $\bar p$ with $\bar{\bar p}=p$; a label is a sign together with a natural number $n(p)$, and the complement changes the sign.

An abstraction with body of type $B$ in $\Gamma,A$ has type $A\to B$ in $\Gamma$. Application requires the argument type to equal the domain and gives the codomain. A conditional has a Boolean test and two branches of the same result type. Pairs have product type, with projections to the respective factors. An injection into a sum takes a term of the indicated summand. A case on $A+B$ binds a variable of type $A$ in its left branch and of type $B$ in its right branch; both branches have the result type. The error $\mathrm{blame}\,p$ is available at every type.

A cast $c=(A \Rightarrow^p B)$ requires consistency $A\sim B$. Either side may be $?$; otherwise bases must agree, and two compound types must have the same outer constructor and consistent components. For arrows the domain check runs from target to source. Given $M : \Gamma \vdash A$, both the cast $M\langle c\rangle$ and, for inert $c$ only, the wrapper $M\langle\!\langle c\rangle\!\rangle$ have type $B$.

**Classification.** For $A\ne ?$, let $g(A)$ keep a base type unchanged and replace both immediate components of a compound type by $?$; these outputs are the *ground types*. A *cross cast* has the same binary type constructor at both ends. Its two component casts retain its label and go from source components to target components, except that the arrow domain cast goes in reverse.

- Both variants treat a cast from a ground type to $?$ and every arrow cross cast as inert.
- Product and sum cross casts are inert in variant 1 and active in variant 2. All remaining casts are active.

**Reduction.** Values are constants, abstractions, pairs of values, sum injections of values and wrappers around values. Write $M\longrightarrow N$ for one step and $\longrightarrow^*$ for zero or more steps. Take the following rules, closed under the indicated evaluation positions. Each such position also propagates a blame error out one level with its label unchanged.

- Evaluate applications and pairs left to right, the second operand only after the first is a value. Other evaluation positions are the test of a conditional, the operand of a projection, injection, cast or wrapper, and the scrutinee of a case. In particular a term under a wrapper may step, and a blame error under a wrapper propagates out of it.
- Apply an abstraction to a value by capture-avoiding substitution, and a function constant to a constant by its interpretation. A Boolean constant selects its branch. Project from a pair of values by selecting a component. On an injected value, substitute the payload into the selected case branch.
- For a value $V$, $V\langle c\rangle$ steps to the wrapper around $V$ for inert $c$, and to $\mathrm{applyCast}(V,c)$ for active $c$.
- Applying a wrapped function to a value casts the argument by the domain cast, applies the underlying function and casts the result by the codomain cast. Projecting a wrapped pair casts the corresponding projection of the underlying pair. A case on a wrapped sum becomes a case on the underlying sum, replacing the bound variable in each branch by the new bound variable cast by the corresponding component cast. These inserted casts are ordinary casts, not wrappers.

For an active cast, $\mathrm{applyCast}$ has the following clauses:

- An identity at a base type or $?$ returns the operand.
- From a non-ground $A\ne ?$ to $?$ insert consecutive casts through $g(A)$. From $?$ to a non-ground $B\ne ?$ insert consecutive casts through $g(B)$. Both casts keep the original label.
- From $?$ to a ground type $H$, on a value wrapped from $G$ to $?$ with $G$ ground, return the enclosed value if $G=H$ and otherwise raise blame with the projection's label.
- In variant 2, a product cross cast applied to a pair of values returns the pair of the two components, each cast by its component cast. A sum cross cast applied to an injected value returns the same injection of the payload, cast by that side's component cast.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. In the printed article, variant 2 applies an active product cross cast to a value $M$ by pairing the two projections of $M$, each cast by its component cast, and an active sum cross cast by a case on $M$ that puts each payload, cast by that side's component cast, back on the same side (§3.3, the operations $\mathrm{eta}_\times$ and $\mathrm{eta}_+$, p. 14, used in §5.3.1, p. 38).

## Sources

- J. G. Siek and T. Chen, [*Parameterized cast calculi and reusable meta-theory for gradually typed lambda calculi*](https://doi.org/10.1017/S0956796821000241), *Journal of Functional Programming* 31 (2021), e30, §§2 and 3 (Figures 1, 3, 5, 6, 8 and 9), §5.1.1 (component casts, p. 31) and §5.3.1 (classification and ground casts, pp. 36–38).
- The paper's [Agda release v2.1](https://github.com/jsiek/gradual-typing-in-agda/tree/v2.1) (p. 4) gives the rules stated here. For the base types, constants and signed labels see [PrimitiveTypes](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/PrimitiveTypes.agda#L13-L38), [Types](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/Types.agda#L79-L101) and [Labels](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/Labels.agda#L7-L16).
- For consistency, terms, evaluation positions and steps in that release see [Types](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/Types.agda#L245-L261), [ParamCastCalculus](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/ParamCastCalculus.agda#L41-L116), [ParamCastAux](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/ParamCastAux.agda#L120-L242) and [ParamCastReduction](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/ParamCastReduction.agda#L62-L163).
- For the active cases see `applyCast` in [GroundInertX](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundInertX.agda#L195-L223) (variant 1) and [GroundCast](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/GroundCast.agda#L263-L312) (variant 2, the product and sum clauses at lines 298–312) in the same release. The wrapper frame is `F-wrap` in [ParamCastAux](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/ParamCastAux.agda#L171-L242) and the base type $\mathsf{Blame}$ is in [PrimitiveTypes](https://github.com/jsiek/gradual-typing-in-agda/blob/v2.1/PrimitiveTypes.agda#L13-L34).
