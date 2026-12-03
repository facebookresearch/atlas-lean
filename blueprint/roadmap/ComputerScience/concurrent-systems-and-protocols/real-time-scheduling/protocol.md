# Protocol

A resource protocol specifies extra admission guards and current dispatch priority. A guard
lists semaphore names that must not be held by *another* job at this instruction. Dispatch rank
is a function of base priority and currently held semaphores, initially equal to base priority.
