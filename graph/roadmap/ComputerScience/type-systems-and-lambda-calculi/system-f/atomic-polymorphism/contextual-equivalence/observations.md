# Boolean and numeral observations in atomic System F

Let $t$ and $u$ be closed terms of the same type $A$ in atomic System F. Choose one observation type:

$$
\mathsf{Bool}=\forall X.\,X\to X\to X,\qquad
\mathsf{Nat}=\forall X.\,(X\to X)\to (X\to X).
$$

For the chosen type $O$, write $t\simeq_O u:A$ if $C[t]=_{\beta\eta}C[u]$ for **every** atomic System F term context $C[-]:A\vdash O$. This means that $C[x]$ has type $O$ under the sole term assumption $x:A$; plugging in either closed term therefore gives a closed observation. The comparison is beta-eta convertibility at the observation type, not convertibility of $t$ and $u$ at $A$.

For $O=\mathsf{Bool}$ the observations are the two Church selectors, $\lambda x y.\,x$ and $\lambda x y.\,y$ in Curry notation. For $O=\mathsf{Nat}$ they are the Church numerals $\lambda f x.\,f^n(x)$ for $n\geq 0$.

## Depends on

- [Typing in atomic System F](atomic-typing.md)
- [Definable connectives and data types in System F](../../curry-style-system-f/definable-connectives-and-data-types-in-system-f.md)
- [η-reduction and βη-conversion of lambda terms](../../../untyped-lambda-calculus/beta-reduction-and-confluence/eta-reduction-and-beta-eta-conversion.md)

## Proof depends on

None (definition).

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §2, p. 27:4 (typed contexts), and §5, Notation 10 and Definition 11, p. 27:10.
