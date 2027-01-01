# Kleene's connectives are monotone in the information order

Let $t$, $f$ and $u$ (true, false and unknown) be the truth values of Kleene's strong three-valued logic. For the
truth order $f < u < t$, the conjunction $a \wedge b$ is the minimum and the disjunction $a \vee b$ the maximum of $a$
and $b$, and the negation $\neg$ exchanges $t$ and $f$ and fixes $u$. In the information order $\sqsubseteq$, the value
$u$ lies below $t$ and $f$, which are incomparable: $a \sqsubseteq b$ if and only if $a = u$ or $a = b$.

The three connectives are monotone in the information order: for all truth values with $a \sqsubseteq a'$ and
$b \sqsubseteq b'$,

$$\neg a \sqsubseteq \neg a', \qquad a \wedge b \sqsubseteq a' \wedge b', \qquad a \vee b \sqsubseteq a' \vee b'.$$

In particular, a connective with the value $t$ or $f$ keeps this value when unknown arguments become $t$ or $f$.

## Remarks

The source's claims beyond the statement above. Each of the three connectives is the greatest monotone extension of the
Boolean connective: every operation on the three truth values that is monotone in the information order and agrees with
the Boolean connective on $t$ and $f$ is, at all arguments, at most the three-valued connective in the information order
(`infoLE_compl_of_extends`, `infoLE_inf_of_extends` and `infoLE_sup_of_extends`, in the file cited below).

## Related topics

- [Ternary extension of a Boolean function](../../computer-systems/synchronous-reactive-languages/ternary-extension-of-a-boolean-function.md). Its values for the three basic gates are these connectives.
- [Constructive circuits versus logical correctness](../../computer-systems/synchronous-reactive-languages/constructive-boolean-circuits-and-logical-correctness.md). Its gates are the negation and the disjunction, in the same information order.

## Sources

- The CSLib contributors, *cslib* at revision 22b39634, `Cslib/Logics/Kleene/Basic.lean`: [`Cslib.Logic.Kleene.Value` and its truth order](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Kleene/Basic.lean#L59-L83), [its complement](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Kleene/Basic.lean#L121-L126), [the information order `Value.InfoLE`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Kleene/Basic.lean#L172-L174), and [the theorems `Value.InfoLE.compl`, `Value.InfoLE.inf` and `Value.InfoLE.sup`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Kleene/Basic.lean#L208-L214), which state the monotonicity of negation, conjunction and disjunction. The file credits the logic to S. C. Kleene, *Introduction to Metamathematics*, North-Holland, 1952, §64 (not read; unverified).
