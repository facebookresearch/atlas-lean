# Fixed-horizon event status from right-censored follow-up

**Definition.** Fix a horizon $h\ge 0$ after a common time origin. Let $T$ be time to a first event and $C$ time to the end of observation, both nonnegative. From the observed time $U=\min(T,C)$ and event flag $\delta=\mathbf{1}\{T\le C\}$ (event wins a tie), classify the endpoint “event by $h$” as follows:

- **Yes** if $U\le h$ and $\delta=1$.
- **No** if $U>h$, or if $U=h$ and $\delta=0$.
- **Unknown** if $U<h$ and $\delta=0$.

Here “no” means known to be event-free through $h$, not known never to have the event. The estimand $P(T\le h)$ concerns the underlying binary endpoint; the third label records what is missing about it, not a third possible biological outcome.

## Why the boundary matters

An event exactly at $h$ is included. Censoring exactly at $h$ under the stated tie convention means $T>C=h$, so the endpoint is known. Earlier censoring only gives $T>C$; it does not decide whether $T\le h$. With $h=3$, censoring at 2 and censoring at 4 are therefore different observations even though both records have the same event flag. No independence assumption is needed to classify what was observed.

## Depends on

- [Observation map of right-censored times](../../../../Probability/nonparametric-survival/survival-regression-and-large-sample-theory/identifiability-under-censoring/censored-obs-map.md)

## Proof depends on

None.

## Sources

- Penn State, [STAT 509 §5.2, “Special Considerations for Event Times”](https://online.stat.psu.edu/stat509/lesson/5/5.2), on what is known up to censoring and the follow-up time and indicator that must be recorded.
- Penn State, [STAT 509 §11.5, “Safety and Efficacy (Phase II) Studies: Survival Analysis”](https://online.stat.psu.edu/stat509/lesson/11/11.5), on survival **beyond** the horizon. The equality cases above follow from the specified event flag.
