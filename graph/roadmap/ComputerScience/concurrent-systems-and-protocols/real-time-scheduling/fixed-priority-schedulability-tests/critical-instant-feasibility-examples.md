# Feasibility examples for the critical instant theorem

Consider three periodic tasks in decreasing priority order. Write each triple as $(C,T,\varphi)$, with run-time $C$ slots, period $T$ slots and first release at time $\varphi$. Each task releases a request every $T$ slots starting at its first release. In each slot the processor runs the first task in the list with an unfinished request, or idles if there is none. It drops an unfinished request at the next release of that task. Such a request overflows. A schedule is feasible if no request overflows. A completed request's response time is its completion time minus its release time.

1. For $(2,5,0), (1,2,0), (1,5,0)$, the second task's first request overflows. The third task's requests released at times $0$ and $5$ have response times $4$ and $5$, respectively.
2. For $(3,6,0), (1,3,1), (1,6,5)$, the schedule is feasible. Keep the same run-times, periods and order, but allow any three nonnegative integer phases. Whenever the first and second tasks release requests at the same time, that request of the second task overflows.

These two examples use the discrete scheduling conventions of [The critical instant theorem](../the-critical-instant-theorem.md).
