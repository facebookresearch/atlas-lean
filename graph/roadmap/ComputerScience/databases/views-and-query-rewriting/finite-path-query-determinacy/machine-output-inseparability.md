# The empty-tape outputs 1 and 0 are recursively inseparable

Let $T$ be the set of Turing machines, and write $\varphi(\varepsilon)$ for the value returned by $\varphi$ when started on the empty tape. The sets

$$
T_{\mathrm{acc}}=\{\varphi\in T:\varphi(\varepsilon)=1\},\qquad
T_{\mathrm{rej}}=\{\varphi\in T:\varphi(\varepsilon)=0\}
$$

are recursively inseparable: no decidable set contains all of $T_{\mathrm{acc}}$ while containing no member of $T_{\mathrm{rej}}$. A machine that does not return a value is in neither specified class.

## Depends on

- [The machine of a single-tape code](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)
- [Output of a halting configuration](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/output.md)
- [Recursive inseparability](../../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md)

## Proof depends on

None.

## Expansion

The paper invokes this lemma as a known result, without giving the proof. A proof must rule out a decider for a separator on machine descriptions; undecidability of one output class alone is not the statement.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Definition 5.1 and Lemma 5.2, pp. 15:7–15:8.
