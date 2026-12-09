# Operational transformation and its convergence conditions

Real-time collaborative editors execute each user's operations locally without blocking and propagate them asynchronously to other replicas. Operational transformation (OT) transforms each remote operation against concurrent local operations so that all replicas converge to the same state; convergence of transformation functions is governed by two algebraic conditions.

**Setting (definition).** A shared object has a set of states $S$, a set of primitive operations $O$ with preconditions (so each operation acts as a partial map on $S$), and a transition function applying operations in sequence. Write $op_1 \circ op_2$ (or the history $op_1 ; op_2$) for executing $op_1$ followed by $op_2$, and write $h_1 \equiv h_2$ for history equivalence: $h_1$ and $h_2$ are legal from a state $st$, have the same length ($|h_1| = |h_2|$), and produce the same resulting state. A *transformation function* $T : O \times O \to O$ takes two concurrent operations $op_1, op_2$ defined on the same state and returns an operation $T(op_1, op_2)$ whose precondition holds after $op_2$ executes. Transformation extends step by step across a sequence: $T(op_3, op_1 \circ op_2) = T\big(T(op_3, op_1), op_2\big)$.

**Convergence conditions (definition).** For concurrent operations generated from a common state:

- **Condition C1 (TP1, state equivalence):**

    $$
    op_1 \circ T(op_2, op_1) \equiv op_2 \circ T(op_1, op_2),
    $$

    meaning that executing $op_1$ then the transformed $op_2$ produces the same state as executing $op_2$ then the transformed $op_1$.
- **Condition C2 (TP2, transformation-order independence):**

    $$
    T\big(op_3,\, op_1 \circ T(op_2, op_1)\big) = T\big(op_3,\, op_2 \circ T(op_1, op_2)\big),
    $$

    equivalently

    $$
    T\big(T(op_3, op_1),\, T(op_2, op_1)\big) = T\big(T(op_3, op_2),\, T(op_1, op_2)\big),
    $$

    meaning that transforming $op_3$ along the two equivalent histories yields the same operation.

These equations constrain the transformation function on operations generated in a common context. A multi-site convergence theorem additionally depends on the integration algorithm (such as adOPTed, GOTO, or SOCT2) and causal delivery.

**Two-site consequence.** If two sites start in the same state, generate one operation each, execute their local operation, and then execute the transformed remote operation, their final states agree (assuming all applications are legal) if and only if C1 holds for that pair.

**Example (a C1 failure in string editing).** Index characters of a string from $1$; $\mathrm{Ins}(p, c)$ inserts character $c$ at position $p$, and $\mathrm{Del}(p)$ deletes the character at position $p$. Consider the position-shift rules of Ellis and Gibbs (1989) as analyzed by Imine et al. (2006, Figure 3 and Section 4.1, Example 4.3; 2003, Figure 3):

- $T_{\mathrm{id}}$ (insert against delete):

    $$
    T_{\mathrm{id}}(\mathrm{Ins}(p_1, c), \mathrm{Del}(p_2)) = \begin{cases} \mathrm{Ins}(p_1, c) & \text{if } p_1 < p_2, \\ \mathrm{Ins}(p_1 - 1, c) & \text{otherwise;} \end{cases}
    $$

- $T_{\mathrm{di}}$ (delete against insert):

    $$
    T_{\mathrm{di}}(\mathrm{Del}(p_1), \mathrm{Ins}(p_2, c)) = \begin{cases} \mathrm{Del}(p_1) & \text{if } p_1 < p_2, \\ \mathrm{Del}(p_1 + 1) & \text{otherwise.} \end{cases}
    $$

Starting from `abc`, site 1 executes $op_1 = \mathrm{Ins}(2, x)$ and site 2 concurrently executes $op_2 = \mathrm{Del}(2)$. Site 1 obtains `axbc` and then applies $T_{\mathrm{di}}(\mathrm{Del}(2), \mathrm{Ins}(2, x))$, which returns $\mathrm{Del}(3)$ and yields `axc`. Site 2 obtains `ac` and then applies $T_{\mathrm{id}}(\mathrm{Ins}(2, x), \mathrm{Del}(2))$, which returns $\mathrm{Ins}(1, x)$ and yields `xac`. Thus C1 fails. Changing the guard in $T_{\mathrm{id}}$ to $p_1 \le p_2$ restores convergence to `axc` on this pair, though Imine et al. (2006, Section 4.2, Example 4.5 and Figures 9–10) show that C2 still fails in a three-site $(\mathrm{Ins}, \mathrm{Del}, \mathrm{Ins})$ scenario on `abc`.

**Boundary.** C1 and C2 specify algebraic obligations on $T$ alone; causal broadcast and integration algorithms are separate layers.

## Depends on

None.

## Proof depends on

None.

## Expansion

A follow-up theorem page can state multi-site convergence for a specific integration algorithm (for instance, adOPTed or the history-transformation framework of Imine et al. 2006, Section 2.3), taking causal delivery, legality, C1, and C2 as explicit hypotheses.

## Sources

- A. Imine, M. Rusinowitch, G. Oster and P. Molli, "Formal design and verification of operational transformation algorithms for copies convergence", *Theoretical Computer Science* 351(2):167–183, 2006, [doi:10.1016/j.tcs.2005.09.066](https://doi.org/10.1016/j.tcs.2005.09.066): Section 2.2, Definitions 2.3–2.9 (operations, histories, legality, history equivalence $\equiv_{st}$ including $|h_1| = |h_2|$, convergence, OT function $T$), Figure 3 (Ellis–Gibbs transformation rules), Definition 2.11 (Condition C1), Definition 2.12 (Condition C2 in explicit nested form); Section 2.3, Definition 2.13 (extension $T^*$ to histories); Section 4.1, Example 4.3 and Figures 6–7 (`Ins`/`Del` C1 counterexample and $p_1 \le p_2$ fix); Section 4.2, Example 4.5 and Figures 9–10 (three-site C2 counterexample on `abc`).
- A. Imine, P. Molli, G. Oster and M. Rusinowitch, "Proving correctness of transformation functions in real-time groupware", *Proceedings of the Eighth European Conference on Computer Supported Cooperative Work (ECSCW 2003)*, Springer, pp. 277–293, 2003, [doi:10.1007/978-94-010-0068-0_15](https://doi.org/10.1007/978-94-010-0068-0_15): Section "Transformational Approach" (displayed conditions C1 and C2) and Section "Verifying Transformation Functions", Figure 3.
- C. A. Ellis and S. J. Gibbs, "Concurrency control in groupware systems", *Proceedings of the 1989 ACM SIGMOD International Conference on Management of Data*, pp. 399–407, 1989, [doi:10.1145/67544.66963](https://doi.org/10.1145/67544.66963): cited as the origin of operational transformation (dOPT) per Imine et al. (2006, 2003).
- M. Ressel, D. Nitsche-Ruhland and R. Gunzenhäuser, "An integrating, transformation-oriented approach to concurrency control and undo in group editors", *Proceedings of the 1996 ACM Conference on Computer Supported Cooperative Work (CSCW '96)*, pp. 288–297, 1996, [doi:10.1145/240080.240305](https://doi.org/10.1145/240080.240305): cited as the origin of TP1/TP2 and adOPTed per Imine et al. (2006, 2003).
