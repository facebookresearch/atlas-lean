# Message complexity of Peterson's ring election

Let $v$ assign distinct natural-number
initial values to the processes $0, \dots, n$ of Peterson's ring, and let $N = n + 1$. In every
reachable state of Peterson's basic algorithm:

1. every elected process has the largest initial value;
2. if no delivery is possible, some process is elected;
3. for every phase $p \ge 1$, the processes that have started phase $p + 1$ are at most half of
   those that have started phase $p$;
4. every process has started at most $\lfloor \log_2 N \rfloor + 1$ phases;
5. at most $2N \lfloor \log_2 N \rfloor + N$ messages have been sent.

Moreover:

6. every execution, a sequence of deliveries from the initial state, has at most
   $2N \lfloor \log_2 N \rfloor + N$ deliveries.

Source's version: Peterson argues phase by phase. An active process survives a phase only if the
active process to its left does not, so at most $\lfloor m/2 \rfloor$ of $m > 1$ active
processes survive a phase, and one active process remains after at most $\lfloor \log n \rfloor$
phases. During each of these phases every process sends two messages, and in the last phase the
one active process sends one message, which is relayed around to the maximum: at most
$2n \lfloor \log n \rfloor + n$ messages in all. No process except the maximum sees its own
initial value. Stated here for every reachable state of the asynchronous ring, with the
processes that have started each phase in place of the active processes of that phase. Added
here: the bound 6 on the deliveries of an execution, each of which receives a message sent before
it.

## Sources

- G. L. Peterson, "An O(n log n) unidirectional algorithm for the circular extrema problem", ACM Transactions on Programming Languages and Systems 4(4) (1982), 758–762: the basic algorithm of Section 2 and its analysis in Section 3.
