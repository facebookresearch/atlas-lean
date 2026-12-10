# Schedule

A packed gate schedule with two input wires and explicit two-wire sharing. A `share`
node computes its two child values once; its body can read either value any number of times
through `left` and `right`. Only members of a sum's index set are scheduled.
