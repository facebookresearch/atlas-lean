# Output of a partial synchronous run

From state `q`, the empty word is sent to the
empty word. On input `a :: w`, emit the letter of the step at `(q, a)` followed by the output
of the run on `w` from its successor state. If any required step is missing, return `none`.
