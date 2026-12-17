# Amortized analysis

Amortization averages the running times of the operations of a sequence over the sequence: the
amortized time of an operation is its actual time plus the change it causes in a potential
function of the data structure, and the total actual time of a sequence is its total amortized
time plus the net decrease of the potential (Tarjan, *Amortized computational complexity*, SIAM
J. Algebraic Discrete Methods 6(2) (1985), §2). The statements here are generic in the
configurations, the cost model and the ordered group of values; the data-structure pages instantiate them.

- [Amortized cost of an operation](amortized-cost.md)
- [Potential method: telescoping identity](sum-cost-eq.md)
- [Potential method: amortized costs bound actual costs](sum-cost-le-sum-amortized-cost.md)
- [Potential method with a nonnegative potential that starts at zero](sum-cost-le-sum-amortized-cost-of-nonneg.md)
- [Potential method with per-operation amortized bounds](sum-cost-le-of-amortized-cost-le.md)

## Related topics

- [Two-list queue](../../linear-structures/two-list-queue/README.md): potential equal to the
  length of the enqueue list.
- [Dynamic table](../../linear-structures/dynamic-table/README.md): potential $2n - m$ for table
  doubling.
- [Binary counter](../../linear-structures/binary-counter/README.md): potential equal to the number
  of one bits.
- [Stack with multipop](../../linear-structures/stack-with-multipop/README.md): Tarjan's stack
  example, potential equal to the stack size.
- [Splay tree](../../b-trees-skip-lists-and-adaptive-trees/splay-tree/README.md): the sum-of-logs potential and the access
  lemma, combined through the per-operation form of the potential method.
- [Disjoint-set data structure](../../disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/README.md):
  union by rank with path compression, whose inverse-Ackermann bound is an amortized one.
- [List update problem](../../../online-algorithms/list-update-problem/README.md): move-to-front,
  analysed with the inversion potential.

- [Amortized Data](amortized-data.md)

- [Amortized Transfer](amortized-transfer.md)

- [Dyn Tab1 Op](dyn-tab1-op.md)

- [Rose Tree](rose-tree.md)

- [U sum](u-sum.md)

- [Unary Amortized](unary-amortized.md)

- [A le U](a-le-u.md)

- [A sum le U sum](a-sum-le-u-sum.md)

- [Acost](acost.md)

- [Acost sum](acost-sum.md)

- [Amortized Transfer](amortized-transfer-2.md)

- [Bin Counter Amortized](bin-counter-amortized.md)

- [Bin Counter Incr](bin-counter-incr.md)

- [Bin Counter Phi](bin-counter-phi.md)

- [Bin Counter TIncr](bin-counter-tincr.md)

- [Bin Counter a incr](bin-counter-a-incr.md)

- [Cost sum](cost-sum.md)

- [Dyn Tab1 Amortized](dyn-tab1-amortized.md)

- [Dyn Tab1 Inv](dyn-tab1-inv.md)

- [Dyn Tab1 Phi](dyn-tab1-phi.md)

- [Dyn Tab2 Amortized](dyn-tab2-amortized.md)

- [Dyn Tab2 Ins](dyn-tab2-ins.md)

- [Dyn Tab2 Inv](dyn-tab2-inv.md)

- [Dyn Tab2 Phi](dyn-tab2-phi.md)

- [Dyn Tab3 Amortized](dyn-tab3-amortized.md)

- [Dyn Tab3 Inv](dyn-tab3-inv.md)

- [Dyn Tab3 Phi](dyn-tab3-phi.md)

- [Inv state](inv-state.md)

- [Multipop Amortized](multipop-amortized.md)

- [Multipop Phi](multipop-phi.md)

- [Queue2 Adjust](queue2-adjust.md)

- [Queue2 Amortized](queue2-amortized.md)

- [Queue3 Amortized](queue3-amortized.md)

- [Queue3 Balance](queue3-balance.md)

- [Queue3 Cost](queue3-cost.md)

- [Queue3 Inv](queue3-inv.md)

- [Queue3 Phi](queue3-phi.md)

- [Queue Amortized](queue-amortized.md)

- [Queue Exec](queue-exec.md)

- [Queue Phi](queue-phi.md)

- [Rose Size](rose-size.md)

- [Rose induct](rose-induct.md)

- [State](state.md)

- [T sum a sum](t-sum-a-sum.md)

- [T sum le U sum](t-sum-le-u-sum.md)

- [T sum le a sum](t-sum-le-a-sum.md)

- [Unary A](unary-a.md)

- [Unary State](unary-state.md)

- [Unary TA](unary-ta.md)

- [Unary aa1](unary-aa1.md)

- [Unary aeq](unary-aeq.md)

- [Unary inv state](unary-inv-state.md)

- [Unary ub](unary-ub.md)

- [Wf](wf.md)
