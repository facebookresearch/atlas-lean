# From cyclic correspondence to one lossy channel

For any finite list of word pairs over a finite alphabet, one can compute
both a two-channel and a one-channel lossy system with a designated control
state. In each system some computation visits that state infinitely often
exactly when a nonempty sequence of pair indices, with repetitions allowed,
gives two concatenations that are cyclic shifts of each other. The list and
individual words may be empty. Channels start empty and a deadlock repeats
forever. Both translations are total on natural-number codes and send
malformed inputs to instances with no such computation.

## Idea

The two queues check opposite sides of the same guess. A round sends each
word to one queue and reads it from the other. The total number of messages
at round boundaries can fall through losses but cannot grow. To use one
queue, tag each message by its original queue. A marker tells the control
when it has put the surviving messages back in order after a receive.

## Statements

- [Cyclic correspondence reduces to recurrence with one or two lossy channels](cyclic-correspondence-to-recurrence.md)
- [Simulating two lossy channels with one for recurrence](one-channel-simulation.md)
