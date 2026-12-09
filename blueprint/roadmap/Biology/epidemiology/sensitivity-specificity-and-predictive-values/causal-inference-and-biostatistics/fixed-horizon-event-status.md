# Fixed-horizon event status from right-censored follow-up

**Definition.** Fix a horizon $h\ge 0$ after a common time origin. Let $T$ be time to a first event and $C$ time to the end of observation, both nonnegative. From the observed time $U=\min(T,C)$ and event flag $\delta=\mathbf{1}\{T\le C\}$ (event wins a tie), classify the endpoint “event by $h$” as follows:

- **Yes** if $U\le h$ and $\delta=1$.
- **No** if $U>h$, or if $U=h$ and $\delta=0$.
- **Unknown** if $U<h$ and $\delta=0$.

Yes entails $T\le h$ and No entails $h<T$; for Unknown, the same observation and censoring time are compatible with nonnegative first-event times both by and beyond $h$. Here “no” means known to be event-free through $h$, not known never to have the event. The estimand $P(T\le h)$ concerns the underlying binary endpoint; the third label records what is missing about it, not a third possible biological outcome.

## Sources

- Penn State, [STAT 509 §5.2, “Special Considerations for Event Times”](https://online.stat.psu.edu/stat509/lesson/5/5.2), on what is known up to censoring and the follow-up time and indicator that must be recorded.
- Penn State, [STAT 509 §11.5, “Safety and Efficacy (Phase II) Studies: Survival Analysis”](https://online.stat.psu.edu/stat509/lesson/11/11.5), on survival **beyond** the horizon.
