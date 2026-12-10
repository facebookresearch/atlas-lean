# Bulow–Klemperer from Myerson's revenue bounds, for any i.i.d. law

Let `ν` be a
probability law of values with legal reports `[a, b]`, `0 ≤ a`, and `φ` an integrable function
monotone on a set carrying `ν`. Suppose the two analytic facts of Myerson's theory hold for
`ν` and `φ` with `n + 1` bidders:

* `hMyerson`: every admissible mechanism earns at most its expected `φ`-surplus;
* `hVickrey`: the no-reserve Vickrey auction earns exactly the expected `φ` of the winner.

Then every admissible mechanism on `n` bidders earns at most the expected Vickrey price with
`n + 1` bidders.

The proof is Roughgarden's: the fallback auction built from the mechanism has the same expected
revenue (`integral_sum_fallbackPay`), is admissible and always sells (`IsAdmissible.fallback`),
and the Vickrey allocation maximizes the expected `φ`-surplus among auctions that always sell
(`integral_sum_mul_le_integral_winner`).
