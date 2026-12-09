# Basic Step

The underlying step of process `i` on input `A`: on a computation event (`A = 0`) or an event
delivering a basic message, the underlying transition runs on the delivered basic messages with
their senders; an event delivering only acknowledgements leaves the underlying state unchanged and
sends nothing.
