# Action traces of parallel heap commands

A global state $(s,h,A)$ has a finite store $s$ mapping identifiers to
integers, a finite heap $h$ mapping integer addresses to integers and a
finite set $A$ of held resource names. Both maps are partial. Write $(s,h)$
when $A$ is empty, in particular at entry. The error outcome is $\mathrm{abort}$.

A trace is a nonempty finite or infinite sequence of actions. To run a
finite trace globally, compose the following partial transitions in order.
Components not mentioned stay fixed.

- An idle action $\delta$ does nothing. An explicit abort causes error;
  every action preserves the error outcome.
- A read of an identifier or a lookup of a cell records a value and requires
  that value there. A write or update replaces the value; disposal deletes a
  cell. For these actions an absent entry causes error, whereas a present
  entry with the wrong read value disables the action.
- Allocation at $l$ with list $(v_0,\ldots,v_n)$, $n\geq 0$, requires all
  addresses $l$ through $l+n$ fresh and installs $v_j$ at $l+j$.
- Acquisition adds an absent resource to $A$, release removes a present
  one, and an unsuccessful try requires it present and leaves $A$ alone.
  Unmet resource or freshness conditions disable the action.

An infinite trace has an error outcome if some finite prefix does; it has
no proper final state. In concatenation, an infinite left operand or an
abort cuts off the suffix. Idle is a unit, but infinite idling is not a
single idle step.

A command $c$ denotes a set $T(c)$ of traces, before checking them against
a particular state. Pure integer and Boolean expressions use the usual
arithmetic and Boolean operations. Evaluation pairs a trace of reads with
the computed result: a constant idles, a variable can read any integer,
and the reads need not be consistent with one fixed store. Sums and
nonempty lists of expressions concatenate evaluations left to right.

- `skip` idles. Assignment evaluates its expression then writes the result.
  A lookup assignment evaluates the address, looks up a value and writes it
  to the target variable. An allocation assignment evaluates a list,
  allocates it at a chosen address and writes that address to the target.
  An update evaluates address then value before updating; disposal evaluates
  the address before deleting.
- Sequencing concatenates traces. A conditional prefixes the selected branch
  by a test with the corresponding result. A while loop repeats a true test
  and the body either finitely often (possibly zero) followed by a false
  test, or infinitely often.
- For $c_1\parallel c_2$ take fair interleavings of a trace from each side,
  preserving both orders and consuming both traces unless cut off. Track
  separate, initially empty sets of held resources. A side may acquire only
  a name held by neither and release only its own; tries do not constrain
  the merge. At any pair of next actions the merge also permits abort if one
  writes an identifier or address read or written by the other. Disposal
  counts as both read and write, allocation as neither. Two reads alone do
  not conflict.
- A critical region `with r when b do c` may wait forever or wait finitely
  often, then acquire $r$, evaluate $b$ to true, run $c$ and release $r$.
  Each wait is a try or an acquisition, false test and release. The body
  cannot contain another region for the same name.
- For `local x = e in c`, evaluate $e$ first. Keep body traces whose
  projection onto $x$ can run from this initial value without outside
  changes, then replace those actions by idles. For `resource r in c` use
  the same restriction and hiding on $r$, starting with $r$ available.
  For infinite traces check the restriction on every finite prefix.

A command is *race-free* from $(s,h)$ if no trace in $T(c)$ leads globally
from $(s,h)$ to abort. This test includes faults such as dangling accesses.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Brookes, [*A semantics for concurrent separation logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/brookes/www/papers/seplogicrevisedfinal.pdf),
  author copy from the author's CMU page, §§2–3 (language),
  §§4.1–4.3, Figure 1 (states and transitions), §§4.4–4.6, Definition 5
  (merging and command traces), §6, Definition 7 (race freedom).
  Journal version: *Theoretical Computer Science* 375(1–3) (2007),
  pp. 227–270 (not read; unverified).
