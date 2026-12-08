# Run Sequential

Sequential reference semantics: fold the operations over the logical array, starting
from the all-zero array. Updates set one entry and yield no answer; each sum appends its
ordered prefix sum. Returns the answers in order and the final array.
