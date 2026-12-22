# A delivery in Peterson's ring election

Let $v$ assign a natural-number initial value to
each process $0, \dots, n$. Delivering at a process $k$ that is not elected removes the oldest
value $x$ from the channel into $k$, if there is one, and $k$ acts as in Peterson's basic
algorithm:

* if $x = v(k)$, process $k$ is elected, whatever its mode, and sends nothing;
* if $x \ne v(k)$ and $k$ is in mode `waitFirst tid`, it sends $\max(\mathrm{tid}, x)$ and
  waits for a second value, keeping $x$ as `ntid`;
* if $x \ne v(k)$ and $k$ is in mode `waitSecond tid ntid`, it survives the phase when
  $\max(\mathrm{tid}, x) \le \mathrm{ntid}$: it takes `ntid` as its new `tid`, starts the next
  phase and sends the new `tid`; otherwise it becomes a relay;
* if $x \ne v(k)$ and $k$ is a relay, it forwards $x$ to its successor.

Each sending appends a value to the channel into the successor of $k$ and adds one to the number
of messages sent.

## Sources

- introduced here, for the basic algorithm of G. L. Peterson, "An O(n log n) unidirectional algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems 4(4) (1982), 758–762, Section 2, which gives it there as the code run by each process of an asynchronous ring.
